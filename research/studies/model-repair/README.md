# Can a classifier ignore a misleading background?

A circle or triangle appears against stripes. In training, the stripes correlate with the shape. At test time the relationship can reverse. In the matched condition, the same foreground appears against two different backgrounds. A classifier that changes its answer has used the background.

The [three-seed results](summary.csv) give the same mean accuracy of 99.45% on the matched condition for ordinary training and for retraining the final layer with balanced examples. Balanced resampling, group distributionally robust optimization and shape isolation reached 100% here. The [paired analysis](../../docs/research/applied/transfer.md) distinguishes getting both images right from giving the same answer twice.

## Reproduce the comparison

From the `research` directory, use Python 3.12 with NumPy 2.3.5. The [generator](run_experiment.py) creates synthetic images in memory. These commands keep new measurements separate from the reported values.

~~~powershell
python -B studies/model-repair/run_experiment.py --output-dir build/model-repair
python -B -c "from pathlib import Path; from tools.research_applied.transfer import repair_pairs; print(repair_pairs(Path('build/model-repair')) == repair_pairs())"
~~~

The comparison checks the paired outcome counts for each method and seed. If they differ, compare [per-seed results](results.csv) and the [split definitions](data_manifest.json) with the files under `build/model-repair`.

## What limits this result?

The same test images were used for each initialization. They give 1,000 matched pairs per run. The three initializations measure variation in training on this task. They do not provide three independent samples of the population of possible images.

The generator separates foreground and background intensity by design. Shape isolation uses that fact. A stronger experiment would let the intensities overlap, hold out new stripe patterns and check whether that intervention still works. The near-perfect baseline leaves little room for an advantage here.

[Training costs](training_cost.csv) include machine-dependent wall time and approximate forward weight multiplications. The latter count excludes other operations and gradients.
