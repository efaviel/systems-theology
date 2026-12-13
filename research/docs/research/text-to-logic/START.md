# Read a passage with TextLogic

You can look up a word, run the Lean reader or rebuild the data. Start with the lightest option that answers your question.

## Look up a word without installing software

1. [Download the Hebrew and Greek reading tables](https://systemstheology.com/downloads/research/textlogic.zip) and extract the ZIP file. It contains a folder named `reader`, with 39 Hebrew Bible files in `hbo` and 27 Greek New Testament files in `grc`.
2. Open `reader/hbo/09-1Sa.tlr` in a text editor that supports UTF-8. Search for `id=090010130012`. This is Hannah at the beginning of 1 Samuel 1:13. Keep the leading zero.
3. Find the next `ref=1SA 1:13` entries. Compare what the narrator describes with what Eli could observe. Then read the [argument about access to another person's thought](../theology/divine-knowledge.md).

Each line is a sentence, a group or a word. The first column gives its depth in the syntax tree. A `w` in the second column marks a word or morpheme. For a second example, look up [the speaker labels in 1 Samuel 23](../history/speakers.md). The [source word guide](PASSAGES.md) lists the exact locations. A projected speaker label is evidence to check against the dialogue.

## Run the Lean reader

Install [Lean through Elan](https://lean-lang.org/install/) and [Git](https://git-scm.com/downloads). The package pins its Lean version. For the examples below use PowerShell. The first build downloads the compiler if needed.

~~~powershell
git clone https://github.com/efaviel/systems-theology.git
cd systems-theology/research/docs/research/text-to-logic
Invoke-WebRequest https://systemstheology.com/downloads/research/textlogic.zip -OutFile textlogic.zip
Expand-Archive -LiteralPath textlogic.zip -DestinationPath .
cd lean
lake build TextLogic textlogic
cd ..
lean/.lake/build/bin/textlogic.exe read reader/hbo/09-1Sa.tlr "1SA 1:13" --workers 2
lean/.lake/build/bin/textlogic.exe read reader/grc/07-1corinthians.tlr "1CO 15:13" --workers 2
~~~

If you already downloaded the tables, put the extracted `reader` folder in `research/docs/research/text-to-logic` and skip the two download and extraction commands. On macOS or Linux the executable is `lean/.lake/build/bin/textlogic`.

Try a longer passage with `reason`. This writes the assumptions and conclusions to a separate directory.

~~~powershell
lean/.lake/build/bin/textlogic.exe reason reader/grc/07-1corinthians.tlr "1CO 15:12-20" --out build/first-corinthians --workers 2
~~~

Inspect the readings and the conditions attached to each result. A proof that a conclusion follows from a reading does not establish that the reading is correct.

## Build the download yourself

Install [Python 3.10 or newer](https://www.python.org/downloads/). From `research/docs/research/text-to-logic`, run the following command. It uses the standard library.

~~~powershell
python -I pipeline/build_reader.py
~~~

The script fetches the same upstream versions of [MACULA Hebrew](https://github.com/Clear-Bible/macula-hebrew), [MACULA Greek](https://github.com/Clear-Bible/macula-greek) and [MACULA speaker annotations](https://github.com/Clear-Bible/speaker-quotations) used for the reading tables. It selects the source XML and supporting files under `build/sources`, converts trees into rows, projects quotations, then checks all 66 books and each cited word in the [source word guide](PASSAGES.md). It writes `build/textlogic.zip`. Repeat with `--offline` to reuse the downloaded inputs. Extract it in a fresh directory to compare with an existing copy.

See [data credits and field definitions](READING-DATA.md). The reading tables exclude the optional Hebrew gloss layer, United Bible Societies dictionary codes and translation notes. The upstream files remain local.

## Check an argument or reproduce the larger study

* To inspect the evidence and alternatives for a claim, follow [Reuse a TextLogic result](REUSE.md). Only Python and the repository are needed.
* To build your own corpus with additional annotations, follow [Running it](README.md#running-it). The [license notes](README.md#data-and-licences) identify the providers and the extra fields.
* To replay the full DDF evidence checks, consult [Replaying the TextLogic bridge](../../../formal/ddf-lean/TEXTLOGIC.md). Its research inputs have to match the ones used in the study. Keep the reading tables in `reader` and the full research inputs in `corpus` so the two cannot be confused.
