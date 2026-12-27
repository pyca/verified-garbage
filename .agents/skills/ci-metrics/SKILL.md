---
name: ci-metrics
description: "Use when asked to check or analyze CI: job and step times, shard balance, duplicate work, failed cache restores, slow jobs, or the Lean build's plan."
---

# Measuring CI

Every CI run keeps a `ci-metrics` artifact for 30 days: every job's and step's
queue and run times, the Lean build's plan, and what each shard restored and
built. Download those rather than scraping logs or building anything:

```sh
python3 ci/ci_metrics.py fetch .ci-metrics 200         # the last 200 runs, as .ci-metrics/<run>.json
python3 ci/ci_metrics.py fetch .ci-metrics --hours 8   # or a time window
python3 ci/ci_metrics.py summary .ci-metrics/<run>.json
```

Read [Collecting and analyzing CI metrics](collecting.md) for coverage,
sharing large collections and the pitfalls of interpretation, and
[the schema](schema.md) before comparing runs or interpreting missing data.
