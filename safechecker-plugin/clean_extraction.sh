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

# P1 diagnostic hooks, after module renaming and template-duplicate removal (bench/PROBE.md).
# The patcher validates all modules and clean evidence before either state changes.
snapshot_args=()
if [[ ${BET2428_CLEAN_SNAPSHOT+set} == set ]]; then
    [[ -n $BET2428_CLEAN_SNAPSHOT ]] || { echo "BET2428_CLEAN_SNAPSHOT is empty" >&2; exit 1; }
    snapshot_args=(--snapshot-clean "$BET2428_CLEAN_SNAPSHOT")
fi
python3 probe_patch.py src "${snapshot_args[@]}" || exit 1
