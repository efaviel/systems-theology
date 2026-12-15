# Can four outputs identify an unknown qubit?

A four-output detector can need four scalar rows and still miss a whole direction of the state. Even keeping the complete outcome distributions in the three paired-record protocols can leave that ambiguity intact.

For one calibrated family there is a short test. Prepare $+Y$ once as an additional **setting**, repeat the trials and estimate the fraction with unequal bits. At the level of exact probabilities, the detector distinguishes every pair of qubit states if and only if that fraction differs from one half. An intermediate nonzero contrast also raises the minimum cost from four rows to six.

[Lean proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CalibratedParity.lean) · [Fifth statistic](fifth-statistic.md) · [Paired records paper](../../../papers/quantum-binary-records-ports/README.md)

[Extend this experiment to any number of bits](panel-reconstruction.md). One parity statistic can carry a state direction missing from every smaller panel.

## Start with the same records

Write the qubit state as $(I+xX+yY+zZ)/2$ in Pauli coordinates, with $x^2+y^2+z^2\le1$. Call the two output signs $i,j\in\{+1,-1\}$. Suppose the recorded joint probabilities on the original plane are

$$p_{ij}(x,0,z)=\frac14\left(1+\frac{jx+iz}{\sqrt3}\right).$$

This is a specific calibration assumption. It can be checked at $+X,-X,+Z,-Z$. The first two are the ordinary and sign-flipped inputs. The two conditional reference outcomes supply the other pair. Affinity then fixes the whole plane. The [five statistics](fifth-statistic.md) alone would give less information. In this family they are $a=(1-1/\sqrt3)/2$, $b=d=r=1/2$ and $t=1/\sqrt3$.

Every qubit measurement extending those probabilities has effects

$$G_{ij}=\frac14\left(I+\frac{jX+h_{ij}Y+iZ}{\sqrt3}\right).$$

Normalization requires $\sum h_{ij}=0$. The eigenvalues are $(1\pm\sqrt{(2+h_{ij}^2)/3})/4$. Thus positivity is exactly $|h_{ij}|\le1$. A label costs one nonzero scalar row when $|h_{ij}|=1$ and two otherwise. Indeed, the rank of a sum of rank-one effects is at most the number of rows, and spectral decomposition attains it separately for each deterministic label.

Two completions illustrate what is missing.

| Choice | $h_{++}, h_{+-}, h_{-+}, h_{--}$ | What it sees | Rows |
| :-- | :-- | :-- | --: |
| $h_{ij}=ij$ | $1,-1,-1,1$ | All three coordinates | 4 |
| $h_{ij}=i$ | $1,1,-1,-1$ | Only $x$ and $y+z$ | 4 |

The first is the tetrahedral symmetric informationally complete measurement. The four unit directions have pairwise inner product $-1/3$. The second cannot distinguish $+Y$ from $+Z$. All output probabilities agree between the devices for **every** real input state, meaning $y=0$. No increase in the number of trials confined to that plane settles which device one has.

## A single parity measurement

Let $d_Y$ be the disagreement probability on the $+Y$ input. Define

$$g=\sqrt3(1-2d_Y)=\frac{h_{++}+h_{--}}2=-\frac{h_{+-}+h_{-+}}2.$$

For an arbitrary input the mean product of the two signs is $gy/\sqrt3$. Their separate means are $(z+\alpha y)/\sqrt3$ and $(x+\beta y)/\sqrt3$ where $\alpha=\sum i h_{ij}/4$ and $\beta=\sum j h_{ij}/4$.

If $g\ne0$, the product mean gives $y$ and the other two means then give $x,z$ for a calibrated detector. If $g=0$, the direction $(-\beta,1,-\alpha)$ is invisible. A sufficiently short step in this direction from the maximally mixed state produces a different physical state with identical outputs. This proves both directions.

One number therefore certifies **whether** inversion is possible. To perform the inversion one also needs $\alpha,\beta$. The same $+Y$ trials supply them if the individual signs are retained. Inverting the product mean amplifies its error by $\sqrt3/|g|$. Near zero the exact criterion can be a poor practical guarantee. A finite-sample claim needs uncertainty bounds on the original calibration as well as on $d_Y$.

## Exactly how many rows?

Fix the plane data and $g$ alone. Allow all completions consistent with them, using the [same scalar-row convention](fifth-statistic.md). For $|g|\le1$ the minimum is

$$
R(g)=
\begin{cases}
4 & g=0\text{ or } |g|=1,\\
6 & 0<|g|<1.
\end{cases}
$$

For the middle range, the two entries within each parity group have sum $2g$ or $-2g$. Two endpoints of $[-1,1]$ can only sum to $-2,0,2$. Each group therefore needs at least one full-rank effect, giving at least three rows per group. For $0\le g\le1$ use

$$(h_{++},h_{+-},h_{-+},h_{--})=(1,-1,1-2g,2g-1).$$

Negate the tuple for negative contrast, using $|g|$ in the formula. It attains the bound in every case. In particular $g=1/2$ requires six rows. At $|g|=1$ all four entries are forced and the tetrahedral measurement is determined up to reflection. The drop in minimum cost at the endpoints is a rank effect. No claim about the number of physical detectors or free randomization follows.

## Scope and sources

The [Lean module](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CalibratedParity.lean) checks equality on the entire real plane, the parity formula, informational completeness on the Bloch ball and the sharp rank-cost minimum in the affine model. It represents each probability as $\sqrt3(4p-1)$. The translation from a positive qubit effect to the coefficient constraint and its rank is the eigenvalue calculation above. This translation is still a paper argument. The [other module](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PairedRecordResponse.lean) works directly with the DDF device for the five-statistic lower bound.

[Carmeli, Heinosaari and Toigo](https://arxiv.org/abs/1111.3509) study informational completeness of joint measurements. [Keith and colleagues](https://arxiv.org/abs/1803.08245) discuss nonidentifiability with incomplete probe states. The refreshed Open Math Agents collection includes the [qubit tetrahedron](https://github.com/lefttosolve2/open-math-agents/blob/127d4493795786fcd82bb9c285493baf1eae4110/proofs/OpenQuantumProblem23.hasSICPOVM_two.lean) and a [new file for the dimension-eight Hoggar example](https://github.com/lefttosolve2/open-math-agents/blob/127d4493795786fcd82bb9c285493baf1eae4110/proofs/OpenQuantumProblem23.sicPOVMs.R2.H1.lean). These are particular constructions. The question here is which other measurements fit the same partial calibration. Priority for this exact combination of assumptions and row count has not been established.
