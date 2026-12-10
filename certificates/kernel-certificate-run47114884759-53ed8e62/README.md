# Official CI kernel certificate: run 47114884759 on commit 53ed8e62

`kernel-certificate-run47114884759.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15726780501) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/frohmanian-metriplectic-ns/actions/runs/47114884759 (conclusion: success)
- Commit: 53ed8e626063d62eca9029164900457ad35e47e0 (main, "Merge pull request #5 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 07:21 CT (13:21 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: dee23b905e87cdfef5f585c4fef5c6e75ca04c4225fe5e2f38ddb1e5d38ee3b7

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 53ed8e62 are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (2725 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 84 theorems in 3 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 4 of 4 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43954576160) are unchanged and kept as history.
