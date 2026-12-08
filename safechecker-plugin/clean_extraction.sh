#!/usr/bin/env bash

SED=`which gsed | which sed`

echo "Cleaning result of extraction"

if [ ! -d "src" ]
then
    mkdir src
fi

shopt -s nullglob # make the for loop do nothnig when there is no *.ml* files

files=`cat ../template-rocq/_PluginProject.in | grep "^[^#].*mli\?$" | sed -e s/gen-src/src/`

if [[ ! -f "src/metarocq_safechecker_plugin.cmxs" ||
           "src/metarocq_safechecker_plugin.cmxs" -ot "theories/Extraction.vo" ]]
then
    cd src
    # Move extracted modules to build the certicoq compiler plugin
    # Uncapitalize modules to circumvent a bug of coqdep with mllib files
    for i in *.ml*
      do
      newi=`echo $i | cut -b 1 | tr '[:upper:]' '[:lower:]'``echo $i | cut -b 2-`;
      if [ $i != $newi ]
      then
          # echo "Moving " $i "to" $newi;
          mv $i tmp;
          mv tmp $newi;
      fi
    done
    cd ..

    # Remove extracted modules already linked in the template_rocq plugin.
    echo "Removing:" $files
    rm -f $files
else
    echo "Extraction up-to date"
fi

# BET-2428's probe (branch bet-2428/probe only; bench/PROBE.md): write the hooks into the extracted
# modules, or check that they are there.  probe_patch.py fails when a text it rewrites is not found
# exactly once, and then the build stops here.
python3 probe_patch.py src || exit 1

# BET-2428's guard profile (branch bet-2428/guard-profile only; bench/PROBE.md, "BET2428-GUARD"): the
# observed guard and its preserved reference in pCUICCallByNeedEta.ml and .mli, after the probe's hooks.
# guard_profile_patch.py accepts only PCAND's pinned extraction and refuses without writing; a missing
# script fails here as well, and the build stops.
python3 guard_profile_patch.py src || exit 1
