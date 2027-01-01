/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

APSP in time O(n^(9999999999999999999999999999999868709765/3504826380749659791760460201648457484821)) = O(n^2.853208380000000...) on the word-RAM of `EndStatement`.

Built on the Lean development of anthropics/formal-math (3sum-apsp, commit
e1a4e6508154ea59f030480661590a9fe3018011, by Anthropic, after the paper of Josh Alman and
Virginia Vassilevska Williams, arXiv:2610.06783), and on the verified APSP submissions it inherits.

Inherited: the proof of Li Xuanji (GitHub: ldct), bigospeedrun/verifier pull request #6, commit
a6e77d9a122e9e3137afbf2e1ac310b2032447f4, which extends that development with deterministic
prime-by-prime filtering, two-digit residue lifting and batched tensor slots
("Prepared with Claude for xuanji (GitHub: ldct)").
Inherited: parameter and numerical refinement by Joshua Wharton, QFEX <joshua@qfex.com>, 2026.
Inherited: the sharper numerical certificate and re-balanced parameters by Hrishik Sai Bojnal
(fringewidth), with Claude, 2026.
Inherited: fractional tensor depth and retuned parameters by usbTypeF, with Claude, 2026.
Inherited: floration/bigOspeedrunning commit 9cc2526b9b29c6444a3c16475954ac11456c09f9 and the
2.9955607132246595 endpoint by emre9690 (absorption retune), whose `Submission/` tree is vendored here.
Inherited: `AsymptoticSpectrumDistance` / `LogEnclosure`, Copyright (c) 2026 Jeroen Zuiddam, Apache-2.0.
Third-party: the `OAISpec` modules are copied from OpenAI's SpectralBooks/OAI Lean library, Apache-2.0
(only change: `import OAI.X` -> `import OAISpec.X`).
Third-party: the `HarfeFP` modules are vendored from harfe/fixed-point-theorems-lean4, commit
770940ddf9878cf61952ed53d910b92bca841838, MIT License, Copyright (c) 2026 harfe (imports renamed,
Mathlib drift fixes).
HarfeFP license (MIT), as required by it:
Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES
OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
All inherited credit lines, license notices and the canonical EndStatement are retained; the merged
files under `Submission/` keep each distinct inherited header once, at the top of the file.

New in this submission: a deterministic integer APSP algorithm by shared rows, an extension of
Yilin Liu's sparse modular listing ("Min-plus products via sparse modular listing",
hexagonmath.org 2612.01673v1), with its sparse prices from Zhou's asymptotic spectral geometry
(arXiv:2611.38525v3). It is formalized here in full: the programs on the challenge RAM, their
cost proofs, the spectral price bounds, and the exact rational certificate of the cost exponent
142660419/50000000 = 2.85320838. The stated endpoint is the 40-digit fraction just above it.
The proof-term tools LinCert and CSE are included. The cited papers are cited, not claimed; the
Lean development is new.
By Joseph Bebel (GitHub josephbebel), with AI assistance from Claude (Anthropic) and GPT (OpenAI), 2026.
-/
import Submission.EndStatement
import Submission.M379

theorem Race.bound : EndStatement.APSP.SolvedInTime ((9999999999999999999999999999999868709765 : Rat) / 3504826380749659791760460201648457484821) :=
  APSPResearch.Modular.SharedRows.apsp_target_sr2_final
