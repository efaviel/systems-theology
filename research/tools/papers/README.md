# Prepare papers for review

Edit the [working papers](../../papers/README.md) in place. For a previous publication, open the [release archives](../../papers/releases/README.md).

From the research directory, select the folder names to include in a local preview.

```powershell
python -B tools/papers/export.py lossless-repeated-reports
python -B tools/papers/export.py grounding-gl-modal-collapse computational-biblical-philology-sheaves --articles
```

Open the `papers/README.md` path printed by the command. Each run writes a separate folder under `build/paper-releases/`. The command reads your current files, including local edits. It leaves the manuscripts and archives untouched.

* Every selection includes the full paper, TeX, citations, licenses and the supporting files listed in [export.py](export.py). `--articles` adds the focused articles available for the selected studies.
* Use `python -B tools/papers/export.py --help` to see the available folders. The original eight papers have review packages. [Paper 9](../../papers/quantum-panel-reconstruction/README.md) stays in the library with its experimental data until its supporting files are selected for distribution.
* Review the selected PDFs against the current TeX and run examples from each paper's folder. The command copies existing PDFs. Typeset changes before preparing a preview. The focused article for paper 6 requires the Oxford University Press authoring template.
* For shared proofs, follow the library links in the preview. For standalone projects, follow the bundled Lean instructions. The statement lists record the previous release and need review when a claim changes.

Keep the complete review folder together so relative links work. A local preview never publishes files or updates the archives.
