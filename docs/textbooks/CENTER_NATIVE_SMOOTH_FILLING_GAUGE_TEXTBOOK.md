Model: codex (GPT-6). Effort: xhigh.

## Amendment 2026-11-01 (post-completion record: representation, provenance, hygiene list)

K5's mathematical proof and conventions are retained. The implementation is COMPLETE at `b79ebdf48e0efb0c974e7d048f84b325c4f330c7`: 49/49 original boundaries plus N30a. This author amendment only spells out the representation of the cap map in P015; it changes no theorem statement, sign, block, correction convention or collar prescription. P015a's re-indexing remains. The sentence is subject to independent amendment review; the accepted earlier mathematics is not re-opened. Earlier candidate/export-wait notices below describe their dated stages and are superseded by this completion status. Exact edits and checks: `ALGEBRA_K5_COMPLETION_AMENDMENT_RECEIPT.md`.

# Amendment 2026-10-30 (block-sign re-indexing; N31 reuse of C5's comparison)

Author amendment candidate; independent review and re-freeze are required. P015a is the only new mathematical paragraph. The source-level C5 zero-comparison export gap is recorded in ALGEBRA_K5_REINDEX_AMENDMENT_RECEIPT.md; no Stage-6 GO is claimed.

# Amendment 2026-10-29 (endpoint_transport on the open interval)

K5 — accepted canonical ordinary mathematical proof. Amendment candidate: P005 now returns each constructed V-trajectory on a possibly point-dependent open interval around [0,1]; no hypothesis or convention changes. Independent amendment review is pending. Original acceptance, 2026-10-21: accepted after independent ordinary mathematical review, with all five numbered corrections incorporated. Review verdict: **ACCEPT WITH LISTED CORRECTIONS**.

Original draft: [CENTER_NATIVE_SMOOTH_FILLING_GAUGE_TEXTBOOK_DRAFT.md](CENTER_NATIVE_SMOOTH_FILLING_GAUGE_TEXTBOOK_DRAFT.md), SHA-256 `34f1dced54a3838b5463dcd71018c44dd145de5c5e2bd03dc97c22d02ec37689`.

Independent review: [CENTER_NATIVE_SMOOTH_FILLING_GAUGE_TEXTBOOK_REVIEW.md](CENTER_NATIVE_SMOOTH_FILLING_GAUGE_TEXTBOOK_REVIEW.md), SHA-256 `b70a74ac8d192517a025e8743a46fcea06355c5811ccf2eeae60dd2426e0789b`.

Corrections incorporated:

1. P002a identifies the exact mathematical receipt, the inner paper's smooth-center definition, the existing native carrier, smooth structure and projection, and the limited outer-paper consumption.
2. P001, P010a, P019 and P020 specify truncated pieces, Hausdorff annular gluing, restriction to a smaller overlap, and exact prescription on a neighbourhood of its compact closure; only the formula at smaller radii is free to change.
3. P011a records both triangle families, height-one rays, directed edge marks, local finiteness, two translation types and unimodularity of the full retained native fan.
4. P012a–P012b prove global freeness using reduced words and finite stabilizers, and verify precisely invariant smooth slices and quotient paracompactness before their use in P017.
5. P019b proves the affine deck-character and translated-meridian calculation for arbitrary admitted attachments, giving p = 12ℓ − 1 from the first full-defect coordinate with the native sign.

Rejected corrections: **none**. Original paragraph labels P001–P022 are retained; additions use sub-labels. The draft and review are preserved unchanged. Their draft/pending-review status is superseded by this header. Acceptance is confined to the stated smooth annular category relative to the accepted C5 theorem and the named native inputs. It does not assert holomorphic LR, normalization at unchanged literal marked c, a shear formula on every positive-radius fibre, or Lean formalization. The accompanying decomposition is derived from this accepted text and is not independently accepted by the mathematical review.

# K5 — CENTER_NATIVE_SMOOTH_FILLING_GAUGE

**P001 — The literal extension is false; conventions and category.** For every nonzero integer \(z\), the fibre map \(S_z=I-z e_\delta\otimes\gamma\) on the **entire** punctured pure native cap has no continuous extension to its central fibre. This obstruction is proved below before any extension assertion. We keep the native column basis \((e_\gamma,e_u,e_w,e_\delta)\), rightmost-first products, positive cusp circuit, \(a_0=(a_1a_2)^{-1}\), signed \((\ell_1,\ell_2)=(1,-1)\), and radial collar \(t=re^{2\pi i s}\), \(R=1/2\). **Additional category choice, explicitly flagged:** smooth comparison maps agree exactly with the prescribed formula on a neighbourhood of the full annular overlap of the truncated pieces; their formulas may change at smaller radii, outside the retained open piece, and thus may change the original whole-open embedding; they transport finite lifts by the stated integral lift gauges. They need not restrict to a specified map on the entire original open piece. They preserve the base, the signed charge, and the local divisor strata, with integral marks transported by the displayed maps. This is an equivalence of smooth assembly diagrams after restriction to an annular overlap, not an equivalence fixing a literal marked period plane. This choice is necessary for the relative extension and is part of the statement of smooth LR here.

*Proof of the obstruction.* In the cone over \((0,0),(1,0),(0,1)\), write chart coordinates \((\xi_0,\xi_1,\xi_2)\). Character evaluation gives
\[
 u_0=\xi_1,\qquad u_1=\xi_2,\qquad t=\xi_0\xi_1\xi_2.
\]
On \(t=r>0\), the native logarithmic marking is
\[
 u_0=\exp(2\pi i x_w-x_u\log r),\qquad
 u_1=\exp(2\pi i x_\delta+x_\gamma\log r).
\]
Thus \(x_\gamma=\log|u_1|/\log r\), and the proposed punctured map has
\[
 u'_0=u_0,\qquad
 u'_1=u_1\exp\left(-2\pi i z\frac{\log|u_1|}{\log r}\right),\qquad t'=t.
\]
For \(0<\alpha<1\), the paths \((1,r^\alpha,r^{1-\alpha})\) all tend to \((1,0,0)\). Their images tend to
\[
 \left(e^{2\pi i z(1-\alpha)},0,0\right).
\]
Choose two values of \(\alpha\) whose difference is not in \(z^{-1}\mathbb Z\). The two limits are distinct even in the quotient: both lie on the orbit for the edge with vertices \((1,0),(0,1)\), and a translating deck element identifying points of this orbit would have to preserve that finite vertex set. Only zero translation does so; the original toric chart is injective. The quotient is Hausdorff, so two distinct image limits contradict continuity. At \(s=0\) the native affine untwisting is zero, so this is also the calculation in the actual affine collar. This proves the obstruction in A01 P024 directly from the native charts. It leaves open, and does not contradict, extension of a map prescribed only on an annulus. ∎

**P002 — Inputs, outputs, and proof status.** This is an ordinary mathematical proof, by GPT-6 (Codex), reasoning effort xhigh, dated 2026-10-21; its independent ordinary review and incorporated corrections are recorded in the acceptance header. No Lean implementation is asserted. The outputs are: the signed residue orbit with stabilizer \(12\mathbb Z\) (P013); relative integral block-shear extension (P006, P015); exact smooth open-translation image \(0\oplus\mathbb Z\) (P017); smooth LR in the category of P001 and P019 (P020); and the coupled change \((r_1,r_2,c)\mapsto(r_1-z,r_2+z,c+z)\) (P021). P022 states precisely the limits of these conclusions.

The geometric predecessor is **C5, CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC, P005–P011 and P027**, equivalently decomposition N20 with its suppliers: a smooth total corrected quotient on an open parameter interval containing \([0,1]\), normal-crossing height charts, joint properness over height and parameter, and deformation prescribed in real period coordinates on a compact annulus. P005 below spells out the flow argument; no mere submersion theorem across a singular fibre is substituted for it. C5 is used at common height, never through its radial homeomorphism. The native cap has its installed toric smooth atlas.

**K3, LIB_MAPPING_TORUS_TRANSLATIONS**, supplies in the order of the outputs in synthesis §6: (1) full defect and translation-isotopy classification; (2) square-zero polynomial untwisting; (3) collar cutoff; (4) equivariant affine sections. We state and prove the smooth versions needed here in P007–P010 and P014, so no unproved smooth strengthening is hidden in that citation. **K4, CENTER_NATIVE_NOETHER_COMPLEMENT**, supplies N1 (signed invariant character), N4 (the affine quotient and finite neighbourhoods), the cusp-diagram portion of N5, and N6 (the retained gluing and the native signed meridian/Euler identification). We do not assume the global gauge-image conclusion of K4 N5: P017 proves it. The extension of the signed charge formula to arbitrary admitted translations is proved directly in P019b, rather than imported as a stronger statement from K4 N6. Native matrix, quotient, and collar inputs are listed concretely in P011 and P014. The accepted cusp-fibre P002–P003b and C5 P018–P018a identify those inputs. No old analytic construction or comparison with an old threefold is used.

**P002a — Mathematical receipt and paper/project alignment; provenance note.** The paper component served is the smooth center package in *S6-three-steps-V8.tex*, §2.1, “The two layers of the center,” Definition “Smooth center package” (label `def:smooth-center`). The intended new smooth filling-gauge receipt states: for every pair of integral finite residues and every smooth translation attachment in the precisely truncated annular category of P019, if its full defect is \((0,b)\), there exists an orientation-preserving diffeomorphism \(F\) from that completed assembly to the retained zero assembly \(X_0\), satisfying \(\pi_0\circ F=\pi\). It carries the finite neighbourhoods and local cusp divisor strata to their specified counterparts and transports the integral marks by the gauges proved here. The stronger normal form retains an arbitrary first defect coordinate \(\ell\) and reduces to the native representative of class \((\ell,0)\).

In the current project, the target carrier \(X_0\) is `Center.Native.ToricClosed 0`, equivalently `Center.Native.closedCenter.Space 0`; its smooth structure is `Center.Native.toricSmoothZero`, and its base map is `Center.Native.toricProjection 0`. This is a new receipt, not an existing theorem at the reviewed HEAD. The outer three-step note's §4.1 Proposition 4.2 and §6.6 L3 can consume this result only with the smooth annular scope stated here. It does not supply the stronger analytic comparison in the inner paper's Interface “Analytic Center Realization,” clause (vii); the accepted analytic comparison remains C6 P032's homeomorphism. This note identifies the receipt separately from the proof; P019b supplies its signed-charge interpretation.

## Free arithmetic and smooth lemmas

**P003 — Signed Chinese remainder action; FREE.** For positive coprime integers \(m,n\), let \(\mathbb Z\) act on \(\mathbb Z/m\times\mathbb Z/n\) by
\[
 z\cdot(a,b)=(a-z,b+z).
\]
This action is transitive, and the stabilizer of every pair is \(mn\mathbb Z\). Consequently \(z\mapsto(-z,z)\) induces a bijection from \(\mathbb Z/(mn)\) to the residue product.

*Proof.* Choose \(u,v\in\mathbb Z\) with \(um+vn=1\). For integer lifts \(a,b\), set \(z=vn a-um b\). Then \(z\equiv a\pmod m\) and \(z\equiv-b\pmod n\), so it sends the pair to zero. A stabilizing integer is divisible by both \(m\) and \(n\). If \(z=mk\) and \(n\mid mk\), multiplying the Bezout equation by \(k\) shows \(n\mid k\), so \(mn\mid z\). The converse is immediate. This proves all assertions, including independence of lift choices modulo \(mn\). ∎

**P004 — Smooth tools; FREE.** We use smooth partitions of unity and local existence, uniqueness, smooth dependence, and compact continuation for smooth vector fields. Here are the mechanisms needed. On a second-countable smooth manifold choose a countable locally finite refinement by coordinate balls, with smaller balls still covering and closures inside the prescribed cover. Euclidean bump functions supported in the larger balls and positive on the smaller ones have a locally finite, positive sum. Division by this sum constructs the partition. In coordinates the integral equation for a smooth vector field is a contraction on a sufficiently small time interval and a smaller closed ball. Its unique solution depends smoothly on initial data by differentiating the integral equation, successively in every derivative. Uniqueness joins coordinate solutions and identifies the inverse with backward flow. A maximal solution staying in a fixed compact set has a uniform further existence time from finitely many such neighbourhoods. These are the standard partition and flow theorems (Lee, *Introduction to Smooth Manifolds*, second edition, Theorems 2.23 and 9.12, Lemma 9.19; [author's book page](https://sites.math.washington.edu/~lee/Books/ISM/)). No global completeness is assumed without this compactness argument.

**P005 — Relative flow in a family with normal-crossing height; FREE.** Let \(\mathcal N\) be a Hausdorff second-countable smooth manifold with maps \(p:\mathcal N\to J\), \(h:\mathcal N\to\Delta_\rho\), where \(J\) is an open real interval containing \([0,1]\). Suppose there are local charts \((w,a)\) in which \(p=a\) and \(h\) is a product of specified complex coordinates, independent of \(a\). Assume \((p,h)^{-1}([0,1]\times K)\) is compact for every compact \(K\subset\Delta_\rho\). On an open neighbourhood of a closed annulus \(A\Subset\Delta_\rho^*\), suppose a smooth field \(W\) satisfies \(dp(W)=1\), \(dh(W)=0\). Then there is a height-preserving diffeomorphism \(p^{-1}(0)\to p^{-1}(1)\), obtained by a flow tangent to every local divisor branch, agreeing on \(h^{-1}(A)\) with the endpoint transport of \(W\). More precisely, for every \(x\in p^{-1}(0)\), there are \(\eta_x>0\) and a curve \(g_x\) which is an integral curve of the constructed field \(V\) on \((-\eta_x,1+\eta_x)\), with \(g_x(0)=x\) and \(g_x(1)=F(x)\). On \([0,1]\), its parameter is \(t\), its height is \(h(x)\), it is also a \(W\)-integral curve when \(h(x)\in A\), and the same local branch-preservation conclusions hold. The margin may depend on \(x\); no uniform margin is asserted.

*Proof.* Every chart supplies its vector \(\partial_a\), tangent to all its coordinate zero sets and satisfying the two differential equations. Patch these vectors by P004. At a point, tangency to each branch and the equation \(dh(V)=0\) are linear conditions; \(dp(V)=1\) survives a weighted sum whose coefficients sum to one. The resulting field \(V_0\) has all required properties. Choose a smooth real cutoff \(\chi(h)\), equal to one on a neighbourhood of \(A\) and supported in the region of definition of \(W\), away from zero. Replace \(V_0\) by \(V=(1-\chi)V_0+\chi W\), extending the cutoff term by zero. This field still has the required equations and divisor tangencies.

For a trajectory starting at \(p=0\), \(p(t)=t\) and \(h(t)=h(0)\). Its part for \(0\le t\le1\) stays in the compact set \((p,h)^{-1}([0,1]\times\{h(0)\})\). Compact continuation gives existence to time one, including the endpoint because \(J\) is open. Local existence at the two endpoints extends this same trajectory to \((-\eta_x,1+\eta_x)\) for some \(\eta_x>0\); these are the open-interval curves constructed by the flow proof, retained without restriction. Backward flow supplies the inverse. Smooth dependence proves both endpoint maps smooth. Tangency and uniqueness imply that a trajectory starting in a branch remains in it while in its chart; inverse flow gives equality of the local stratum types. On the prescribed annulus height is constant, hence \(\chi=1\) throughout each trajectory, proving the prescription. “Preserving strata” here means preserving the strata continued through the total family, not fixing every point of the divisor. ∎

**P006 — Integral block-shear extension; FREE.** Let \(g\ge1\), \(B\in\mathrm{GL}_g(\mathbb Z)\), and retain a locally finite, integral unimodular triangulation of \(\mathbb R^g\), invariant under \(\mathbb Z^g\), with finitely many simplices modulo translations. Assume its toric gluing is Hausdorff with the usual open character charts. Let \(N_0\) be its pure toric cap. Use pure periods
\[
 \Pi^0_\zeta=[-\zeta B,I_g],\qquad q=e^{2\pi i\zeta},
 \qquad M_B(x,y)=(x,y+Bx).
\]
For each \(L\in M_g(\mathbb Z)\), after restriction to a sufficiently small disc, there is a smooth height-preserving self-diffeomorphism \(D_L\) of \(N_0\), preserving the divisor strata, which on any prescribed compact annulus in that disc is
\[
 (x,y)\longmapsto(x,y+Lx)
 \tag{1}
\]
in these pure real period coordinates. One may require equality on an open neighbourhood of the annulus. The assertion is existence for each \(L\), not a chosen group action \(L\mapsto D_L\).

*Proof.* Apply C5 with its period coefficient \(-B\) and constant correction \(aL\), \(a\in(-\epsilon,1+\epsilon)\). Explicitly the deck maps are
\[
 (u,q,a)\longmapsto
 (u\,q^{-Bj}\exp(2\pi i aLj),q,a),\qquad j\in\mathbb Z^g.
 \tag{2}
\]
These formulas extend across the divisor by the horizontal torus action and fan translation. The uniform quotient and properness conclusions of C5 P008a–P011 supply the hypotheses of P005. Here \(\operatorname{Im}(aL)=0\), so real invertibility is especially transparent: \(\operatorname{Im}(-\zeta B+aL)=-(\operatorname{Im}\zeta)B\) is invertible throughout the parameter interval.

On the punctured family use \(v=y+(-\zeta B+aL)x\), with \((x,y)\) real modulo their integer lattices. Under \(\zeta\mapsto\zeta+1\), the same point has coordinates \((x,y+Bx)\), independently of \(a\). Under lattice shifts the identifications of \((x,y)\) are also independent of \(a\). Therefore keeping \((x,y,q)\) fixed defines a globally smooth field on the punctured total quotient with \(dp=1\), \(dh=0\). P005 applies with this field on a neighbourhood of the chosen annulus.

At \(a=1\), \(\exp(2\pi iLj)=1\) for every integral \(j\). Thus the full endpoint deck action on the toric space equals the action at \(a=0\), including at the divisor, and the endpoint quotient is literally \(N_0\). The endpoint flow, read through that equality, is a self-diffeomorphism. On the prescribed annulus its output is
\[
 \Pi^1_\zeta(x,y)=\Pi^0_\zeta(x,y+Lx),
\]
which proves (1) with its positive sign. The two lower block shears commute, so (1) also descends to the mapping-torus collar. The filled map comes from the flow; its formula near the divisor has not been asserted to be (1). ∎

The unimodularity assumption on \(B\) is the precise hypothesis of the C5 input. A03's wording “integral invertible” is used here in this sense. No assertion for a merely rationally invertible integral \(B\), or for a rational \(L\), is needed or inferred.

**P007 — Smooth equivariant affine sections; FREE.** Let a discrete group \(G\) act smoothly and properly on a second-countable manifold \(U\), with finite stabilizers and slice neighbourhoods \(V\) satisfying \(gV\cap V=\varnothing\) for \(g\) outside the stabilizer. Assume the quotient is Hausdorff and paracompact. For a real finite-dimensional representation \(R\) and a cocycle \(\lambda_{gh}=\lambda_g+R_g\lambda_h\), there exists a smooth \(h:U\to E\) satisfying
\[
 h(gb)=R_g h(b)+\lambda_g.
 \tag{3}
\]
All such sections form a nonempty affine space, hence any two are joined by smooth affine interpolation.

*Proof.* At a stabilizer \(H\), the affine action \(v\mapsto R_hv+\lambda_h\) fixes
\(c_H=|H|^{-1}\sum_{h\in H}\lambda_h\): left multiplication permutes the summands, and affine maps preserve averages of total weight one. The constant section \(c_H\) on an \(H\)-invariant slice extends equivariantly to its saturation. It is well-defined because different choices differ by an element of \(H\), and is smooth on every translated slice.

For clarity the patching functions can also be smooth, even at the fixed points. Take a locally finite refinement of the quotient slice cover with closures inside slice images, and smaller such sets still covering. On each corresponding slice choose a smooth nonnegative bump positive over the smaller set and supported inside the larger slice. Average it over \(H\), extend by translates to its saturation and by zero outside. Slice disjointness makes this a smooth invariant function. One can choose these sets relatively compact in the slice images; local compactness and paracompactness give this refinement. Their locally finite sum is positive. Divide by it to obtain invariant smooth weights summing to one. The weighted sum of the local affine sections is smooth and satisfies (3), because invariant weights of total weight one commute with affine combinations. Subtracting two sections gives a homogeneous equivariant map, so affine interpolation proves the last assertion. ∎

**P008 — Smooth full translation defect; FREE.** For a lattice \(\Lambda\subset E\), \(M\in\operatorname{Aut}(\Lambda)\), and \(d\in E\), use the affine mapping-torus convention
\[
 (x,s)\sim(Mx+d,s+1).
\]
A fibre translation is given by a smooth \(b_T:\mathbb R\to E/\Lambda\) satisfying \(b_T(s+1)=M b_T(s)\). Its full defect is
\[
 [\lambda]\in C_M:=\Lambda/(I-M)\Lambda,
 \qquad \lambda=b(s+1)-M b(s),
 \tag{4}
\]
where \(b\) is any smooth real lift. It is constant in \(s\), independent of the lift as a class, and classifies smooth isotopy through fibre translations. The same assertions hold on a collar \(\mathbb R\times I\), where \(I\) is an interval of radii.

*Proof.* The lift exists because \(\mathbb R\) (or \(\mathbb R\times I\)) is simply connected; local inverse charts for the lattice covering make a continuous lift smooth. The expression in (4) is continuous and lattice-valued, hence constant. Changing the lift by \(\mu\in\Lambda\) adds \((I-M)\mu\). A smooth isotopy lifts on the simply connected product with its parameter interval, so its lattice defect is constant. Conversely, if two classes agree, adjust one lift by a lattice constant to make their defects equal. Affine interpolation then descends to the required smooth isotopy; inverses of the translations are smooth throughout.

Every class occurs: prescribe a smooth path from zero to \(\lambda\) on \([0,1]\), constant near the endpoints, and extend by \(b(s+1)=Mb(s)+\lambda\). All derivatives match at the seams. For a collar the same representative may be independent of radius. This proves surjectivity and the classification. Notice that \(d\) cancels from the translation equivariance equation. ∎

**P009 — Zero-defect cutoff; FREE.** A smooth translation on a compact collar annulus with zero class in (4) extends, from a slightly smaller annulus, to a smooth automorphism of the whole open piece, supported in its cusp end and equal to the identity outside a larger end neighbourhood.

*Proof.* Adjust a real lift so that its defect is literally zero: \(b(s+1,r)=M b(s,r)\). On a neighbourhood of the prescribed compact annulus choose a smooth radius cutoff equal to one there and with compact support in the radius interval where \(b\) is defined. The lift \(\chi(r)b(s,r)\), extended by zero, is smooth and still has zero defect. Translation by its reduction modulo \(\Lambda\), with radius and base angle unchanged, is a diffeomorphism; its inverse uses the negative lift. Extend by the identity outside the open end. Smooth vanishing near the outer edge proves smooth gluing. This is precisely the collar cutoff needed for annular attachments. It asserts no extension across the filled divisor. ∎

**P010 — Annular restriction and gluing; FREE.** Suppose a smooth completion is given by an open piece \(O\) with compact product end \(A\times(0,a)\) and a cap \(N\), identified over this whole punctured end by a smooth base-preserving map. Assume \(A\times(0,b]\) has closed image in \(O\) for small \(b\), and height gives the corresponding cap sublevels. For \(0<b<c<a\), the same completed manifold is obtained by restricting \(O\) to the complement of that closed end of radius at most \(b\), and \(N\) to height less than \(c\). Their overlap is the annulus \(b<r<c\).

*Proof.* These restricted images are open in the original completion and cover it: the cap covers the removed small end and divisor, while the retained open piece covers everything at larger radius. Their intersection is exactly the stated annulus, with the same transition as before. Hence their smooth atlases and quotient identifications give the original manifold. If maps of the two restricted pieces agree on this overlap, their union is smooth; applying the same argument to their inverses proves that the union is a diffeomorphism. The maps need not agree with specified maps on the discarded parts of the two pieces. ∎

**P010a — Truncated annular gluing is a smooth manifold; FREE.** Suppose the smooth open piece and cap of P010 are instead given separately, with a smooth base-preserving attaching diffeomorphism defined on a neighbourhood of a closed positive-radius annulus. The base is Hausdorff; its cusp neighbourhood has the specified angle-radius coordinate, and the end and punctured cap contain the full fibres over that neighbourhood. Choose \(0<r_-<r_+<\rho\) inside this coordinate region and inside the prescription interval. Put
\[
 O_{>r_-}=O\setminus e(A\times(0,r_-]),\qquad
 N_{<r_+}=\{y\in N:|h(y)|<r_+\}.
\]
Assume the smaller closed end is closed in \(O\), so both pieces are open manifolds. Glue their full overlap \(r_-<|h|<r_+\) by the given attaching diffeomorphism. This produces a Hausdorff second-countable smooth manifold over the base. Restricting further to \(r_-<r'_-<r'_+<r_+\) gives the same completed manifold, with the restricted attachment. Comparison maps that agree exactly on the whole overlap, and whose inverses also agree there, glue to a diffeomorphism.

*Proof.* Different base images have disjoint inverse-image neighbourhoods. Near any fixed base image in the cusp coordinate, one of the two pieces contains all representatives over a sufficiently small base neighbourhood. For radii at most \(r_-\), choose that neighbourhood inside radius \(r_+\), so the cap contains all representatives; near radius \(r_+\) choose it above \(r_-\), so the open piece does. In the intermediate range both descriptions are identified by the attaching diffeomorphism. At either endpoint radius only one piece is present. Away from the cusp only the open piece occurs. In each such neighbourhood the quotient is therefore represented by an open subset of one Hausdorff piece, separating distinct points over the same base image as well. This proves Hausdorffness. Images of countable bases of the two pieces form a countable base because the quotient gluing inclusions are open. The piece charts have smooth transitions on their full overlap and thus define a smooth atlas.

On shrinking, every discarded part of one piece is represented by the retained part of the other: the open piece loses only radii at most \(r'_-<r'_+\), while the cap loses only radii at least \(r'_+>r'_-\). The induced open images still cover the original quotient and have exactly the restricted transition. They give the same smooth manifold. The last assertion now follows by gluing the maps in these charts, and then gluing their inverses. Choose the overlap with compact closure inside the prescription region, so exact agreement on a neighbourhood of that closure supplies agreement everywhere required. This never glues two untruncated pieces using only an annulus. ∎

## Native data and their smooth gauges

**P011 — Native input data; CHARGED.** In the fixed basis the matrices are
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},\quad
 A_2=\begin{pmatrix}1&0&0&0\\0&0&-1&0\\-6&1&0&0\\3&0&1&1\end{pmatrix},
\]
\[
 M_0=(A_1A_2)^{-1}=\begin{pmatrix}1&0&0&0\\0&1&0&0\\0&1&1&0\\-1&0&0&1\end{pmatrix},
 \quad B_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
 \tag{5}
\]
Write \(E=\Lambda\otimes\mathbb R\), \(T=E/\Lambda\), \(K=\ker\gamma\), \(\gamma(x)=x_\gamma\), and \(N_\Lambda=M_0-I\). Then
\[
 N_\Lambda(a,b,c,d)=(0,0,b,-a),\quad N_\Lambda^2=0,\quad
 \ker N_\Lambda=\operatorname{im}N_\Lambda=\mathbb Ze_w\oplus\mathbb Ze_\delta.
 \tag{6}
\]
The image equality is integral: \(N_\Lambda e_u=e_w\), \(N_\Lambda(-e_\gamma)=e_\delta\). Consequently
\[
 C_{M_0}\simeq\mathbb Z^2,\qquad[(a,b,c,d)]\longmapsto(a,b).
 \tag{7}
\]
The use of \(I-M_0\) instead of \(N_\Lambda\) does not change this subgroup.

The native base is \(\mathbb H\) with the smooth proper action of \(\Gamma=C_3*C_4\), finite stabilizers, and Hausdorff metrizable coarse quotient. The open space is the quotient of \(\mathbb H\times T\) by the affine generators with linear parts \(A_i\) and translations \(v_i/m_i\), where
\[
 (m_1,m_2)=(3,4),\quad v_1=(1,2,-4,0),\quad v_2=(-1,-3,3,0).
 \tag{8}
\]
The actual total actions are free; finite charts are their quotient charts. The established native product cusp end has compact affine mapping-torus section, and its smaller closed ends are closed in the open center. Its cap has the full retained periodic fan specified in P011a and the installed toric smooth atlas; the collar and its inverse are smooth at positive radius. These are the native quotient, end, and smooth-overlap inputs, not new conclusions from the displayed matrices. Their suppliers include `Lattice`, `TriangleGroup`, `OpenCenter`, `CuspLift`, `CuspEndProper`, `ToricCap/CollarParam`, `ToricCap/Collar`, and `Smooth/{OpenCenter,ToricCap,Overlap,OverlapInverse,ClosedCenter}`. Cohomological parallel transport is \((A_i^{-1})^{\mathsf t}\); pullback by the torus map itself is \(A_i^{\mathsf t}\).

**P011a — The full retained fan; CHARGED specification.** The native fan consists of the cones over both families of triangles
\[
 ((a,b),(a+1,b),(a,b+1)),\qquad
 ((a+1,b),(a,b+1),(a+1,b+1)),\qquad (a,b)\in\mathbb Z^2,
\]
with all rays at height one. In the horizontal basis \((e_w,e_\delta)\), retain the directed edge marks \(e_w\), \(e_\delta-e_w\), and \(-e_\delta\). This is the fan of the accepted cusp-fibre P002–P003b and C5 P004, not data reconstructed from monodromy. It is locally finite, has two triangle types modulo \(\mathbb Z^2\), and each triangle is unimodular: subtracting one height-one ray from the other two gives determinant \(\pm1\). Its Hausdorff open toric charts and smooth quotient atlas are the native inputs already cited in P011. The single cone used in P001 is one chart of this complete retained fan.

**P012 — Admitted finite fillings and the centralizer; CHARGED.** As required by the filling convention, the admitted finite vectors are exactly
\[
 v_i(r_i)=v_i+r_i e_\delta,\qquad r_i\in\mathbb Z,
 \tag{9}
\]
with integral lift gauge \(r_i\sim r_i+m_i n\). This is the specified class of fillings, not a claim about all conceivable local fillings. The fixed equations for \(A_1\) give \(x_u=2x_\gamma\), \(x_w=-4x_\gamma\); those for \(A_2\) give \(x_u=3x_\gamma\), \(x_w=-3x_\gamma\). The last coordinate is free. Thus (9) is also exactly the list of invariant vectors of charges \(+1,-1\), respectively. The associated torus action is unchanged when \(r_i\) changes by \(m_i n\). Its chosen real lift changes by \(n e_\delta\), which is recorded rather than identified as the same lift.

Each finite action remains free: a fixed point of a nontrivial \(j\)-th power would imply \(j\gamma(v_i(r_i))/m_i\in\mathbb Z\), impossible for \(0<j<m_i\). The passage from the cyclic factors to the whole action, and the slice hypotheses needed later, are justified next.

**P012a — Global freeness and quotient charts; FREE group argument, CHARGED application.** If \(g\) fixes a point of \(\mathbb H\times T\), it fixes its base point. Properness of the discrete base action makes that base stabilizer finite, so \(g\) has finite order. Every nonidentity finite-order element of \(C_3*C_4\) is conjugate to a nonidentity element of a factor. Indeed, conjugate a reduced word to a cyclically reduced one: when its first and last syllables are in the same factor, conjugating the first syllable to the end and reducing shortens the word, until this is no longer possible. A cyclically reduced word of length at least two has its first and last syllables in different factors. Its positive powers concatenate without cancellation and have unbounded length, so it has infinite order. A nonidentity finite-order cyclically reduced word must therefore have length one.

If \(g\) fixed a point, conjugating that point would give a fixed point for a nontrivial factor power, contradicting \(j\gamma(v_i(r_i))/m_i\notin\mathbb Z\) for \(0<j<m_i\). Thus the entire diagonal action is free. Properness on the total space follows from properness of the base action: the returning group elements for two compact sets are contained in those for their compact base projections. Freeness and this compact-return bound give smooth quotient-covering charts, including over the finite base points. No freeness of the base action is asserted.

**P012b — Native slices for affine averaging; FREE proper-action argument, CHARGED application.** At a base point \(b\) with finite stabilizer \(H\), choose a relatively compact neighbourhood \(W\). Only finitely many \(g\) have \(g\overline W\cap\overline W\ne\varnothing\). For each of these outside \(H\), separate \(b\) and \(gb\) and shrink a neighbourhood of \(b\) inside \(W\) until its intersection with its \(g\)-translate is empty. Intersect the finitely many resulting neighbourhoods, then intersect with all their \(H\)-translates. The resulting smooth open neighbourhood is \(H\)-invariant; any translate outside \(H\) is disjoint, because it is either among the excluded finite returns or already disjoint from \(W\). These are exactly the slices required in P007. This is the precise-invariance argument of the accepted cone-points textbook P043. The native coarse quotient is Hausdorff metrizable, hence paracompact. Finite stabilizers, rather than a free base action, are the input to averaging.

**P012c — The native centralizer; CHARGED.**

Since \(\gamma(e_\delta)=0\), the maps \(S_z=I-z e_\delta\otimes\gamma\) satisfy \(S_zS_t=S_{z+t}\) and \(S_z^{-1}=S_{-z}\). The identities \(\gamma A_i=\gamma\), \(A_i e_\delta=e_\delta\) show that \(S_z\) commutes with both generators. It fixes \(K\) pointwise, acts identically on the quotient and on the cusp kernel and quotient, and preserves the exchange. It has determinant one. For the conserved lattice form
\[
 Q_\Lambda(x,x')=6(x_\gamma x'_\delta-x_\delta x'_\gamma)
                    +x_u x'_w-x_w x'_u,
\]
the extra two terms under \(S_z\) cancel, so the form is preserved. This establishes the needed signed integral marking properties directly.

**P013 — Native residue action; CHARGED application of P003.** Since \(\gamma(v_1)=1\) and \(\gamma(v_2)=-1\),
\[
 S_zv_1(r_1)=v_1(r_1-z),\qquad S_zv_2(r_2)=v_2(r_2+z).
 \tag{10}
\]
Thus there is one orbit on \(\mathbb Z/3\times\mathbb Z/4\), with stabilizer \(12\mathbb Z\). An explicit normalizing integer is
\[
 z_0=4r_1+3r_2.
 \tag{11}
\]
All normalizing integers are \(z_0+12k\). This is a stabilizer of the residue pair only, not a computation of automorphisms of a completed marked object. The arithmetic alone asserts no extension over a cap.

**P014 — Affine shifts and the literal collar; FREE formula and CHARGED substitution.** For a square-zero \(N_\Lambda=M-I\) and affine shift \(d\), set
\[
 k_d(s)=s d+\tfrac12s(s-1)N_\Lambda d.
 \tag{12}
\]
Expansion gives \(k_d(s+1)=Mk_d(s)+d\). Therefore \(x\mapsto x-k_d(s)\) intertwines the affine mapping torus with the linear one. A commuting linear map \(S\) satisfies \(k_{Sd}=Sk_d\).

In (9) the cusp shift is the actual product-inverse shift
\[
 d(r)=-M_0\left(\frac{v_1(r_1)}3+A_1\frac{v_2(r_2)}4\right)
      =c_0-\left(\frac{r_1}3+\frac{r_2}4\right)e_\delta,
 \quad c_0=\frac1{12}(-1,1,-1,4).
 \tag{13}
\]
In particular \(\gamma(d(r))=-1/12\), and \(d(r_1-z,r_2+z)=S_zd(r)\). The positive-radius cap collar is
\[
 f_{d(r)}([x,s],r)=
 \left[\left(\exp\bigl(2\pi i\Pi^0_{\zeta_t}(x-k_{d(r)}(s))\bigr),t\right)\right],
 \quad \zeta_t=s-\frac{i\log r}{2\pi},\quad
 \Pi^0_{\zeta_t}=[-\zeta_tB_0,I_2].
 \tag{14}
\]
The symbol \(r\) in the argument of \(f\) denotes radius; the pair \((r_1,r_2)\) denotes residues. Formula (14) descends because \(\Pi^0_{\zeta+1}M_0=\Pi^0_\zeta\) and (12) has the stated affine covariance. It is the native collar: the repository's `isotopy` is \(-k_{c_0}\), so its formula \(x+\mathrm{isotopy}(s)\) is exactly \(x-k_{c_0}(s)\). For other shifts the same polynomial and the same logarithmic chart give smooth inverse coordinates at positive radius. These formulas do not replace the radial collar by a holomorphic exponential collar.

**P015 — Native shear over finite pieces and the pure cap; CHARGED.** The map \((b,x)\mapsto(b,S_zx)\) conjugates the affine finite torus generators for residues \((r_1,r_2)\) to those for \((r_1-z,r_2+z)\). It therefore induces a smooth map of the whole open quotients and their finite neighbourhoods. By P013, a choice of this map followed by the finite lift identification gives a base-preserving diffeomorphism from every admitted open quotient to the native one. Consequently the native compact product-end and closed-smaller-end properties hold for every admitted open quotient: the cusp ends and their smaller closed subsets are specified by the same base radius. On the pure cusp choose
\[
 L_z=\begin{pmatrix}0&0\\-z&0\end{pmatrix}.
\]
With blocks \((e_\gamma,e_u)\), \((e_w,e_\delta)\), formula (1) is precisely \(S_z\). Given a compact collar annulus \(0<a<b<1\), P006 supplies the filled integral shear on a sufficiently small height neighbourhood of radius \(\rho>0\). Compose the block-sign re-indexing of P015a with the zero-correction quotient-to-native-cap homeomorphism to express it in the native cap. Put \(m=\min(a,\rho)>0\), and prescribe the filled shear on \([m/5,4m/5]\). On \(\lVert t\rVert<3m/5\) take this conjugated filled shear; outside that region take the explicit affine collar shear. The real-period formula identifies the two maps on \(2m/5<\lVert t\rVert<4m/5\), so their smooth maps and inverses glue, preserving height, orientation and the divisor strata. The resulting cap diffeomorphism \(D_z\) has the prescribed collar formula on \(3m/5<\lVert t\rVert<1\), a neighbourhood of the chosen compact annulus \([a,b]\). By (12)–(14), on that annulus it satisfies the exact identity
\[
 D_z\circ f_{d(r)}=f_{d(r_1-z,r_2+z)}\circ S_z.
 \tag{15}
\]
Thus it is the correct map for the actual affine collar, not just its linearized monodromy. This proves A03 Proposition 2.8 in the required native specialization. It also identifies the category and the extent of the prescription missing from any literal punctured interpretation.

**P015a — Block-sign re-indexing of periodic fans.** Let P be a periodic height-one fan with unimodular block B, and let P⁻ have the same fan and height-one function, block −B, and shear permutation m↦P.shears(−m). For a holomorphic correction C on the same disc put C⁻=−C, retaining its radius; then the corrected action for (P⁻,aC⁻) at m equals the corrected action for (P,aC) at −m: both the lattice shear and exp(2πi aC(q)m) agree, on every character chart including its divisor. The identity on the height tube therefore descends to a canonical homeomorphism Filled(P⁻,aC⁻)→Filled(P,aC), preserving the height and every local divisor crossing; through the quotient local biholomorphisms it is biholomorphic, hence smooth and complex-orientation preserving. The same re-indexing on the tube times the parameter interval transports FillingData, including freeness, properness and the joint product charts. Its real-period formula is [n+(ζ(−B)+a(−C))m]↦[n+(ζB+aC)(−m)]; thus integral corrections L and −L and the real label x and −x must be paired, while y, q, the positive peripheral circuit and all native marks are fixed. This is the identity on points and a change of lattice-generator labels, not a change of the native block convention. K5's periodic fan is the landed C6 signedNativePeriodicFan with block −B₀; the C5 helper with block B₀ is its sign re-indexing (fan and height-one data agree; shear permutations are forced by the injective cone family). In P015 use the C5 zero-correction quotient-to-cap comparison composed with this re-indexing; apply the integral shear on the C5 side with −L if transported to that side. The resulting native formula is still y↦y+Lx. The collar, signed charge, orientation and K7/K8 dictionary are untouched.

**P016 — Changing a finite lift changes the collar by zero defect; CHARGED.** After (11), write \(r_1-z=3q_1\), \(r_2+z=4q_2\). The normalized torus actions are then exactly the zero-residue actions, but their lifted cusp shift is
\[
 d'=c_0-qe_\delta,\qquad q=q_1+q_2.
\]
Set \(t_*=q e_\delta\), so \(c_0=d'+t_*\) and \(M_0t_*=t_*\). The affine mapping-torus identification from shift \(d'\) to shift \(c_0\) is
\[
 [x,s]\longmapsto[x+s t_*,s].
 \tag{16}
\]
It is well-defined since the differences of its two deck expressions are \(t_*\), and on real lifts the required equality is exact: \(d'+(s+1)t_*=c_0+sM_0t_*\). Also \(k_{c_0}=k_{d'}+s t_*\), so (14) gives \(f_{c_0}\circ(16)=f_{d'}\).

The actual open-end parametrizations, when read with the identical torus action, identify the same point by \([x,s]\mapsto[x,s]\); this is well-defined modulo the integral shift \(t_*\). Consequently changing from one retained collar to the other contributes the translation \(s t_*\), up to inversion according to direction. Its defect is \(t_*\), whose class is zero in (7), since \(e_\delta=N_\Lambda(-e_\gamma)\). P009 removes that annular difference. This verifies explicitly that the finite lift gauge used to pass from divisible residues to literal zero does not secretly create a first winding coordinate.

**P017 — Global smooth translations have image exactly \(0\oplus\mathbb Z\); CHARGED.** For any admitted residues, let \(\mathcal T_O\) consist of the translations induced by smooth maps \(h_T:\mathbb H\to T\) satisfying \(h_T(gb)=A_g h_T(b)\). Their boundary classes under (7) are exactly \(0\oplus\mathbb Z\). The maps are smooth at the finite points, preserve the finite power vectors, and fix the base.

*Containment.* Lift \(h_T\) smoothly to \(h:\mathbb H\to E\). For each \(g\), \(\lambda_g=h(gb)-A_gh(b)\) is lattice-valued and constant on the connected base. Substitution at \(ghb\) proves the cocycle law. Applying invariant \(\gamma\) gives a homomorphism \(\Gamma\to\mathbb Z\), which vanishes because both finite-order generators map to zero. Hence the first coordinate of \([\lambda_{a_0}]\) is zero. Restricting to \(b=b(s,r)\) with \(b(s+1,r)=a_0b(s,r)\) identifies \(\lambda_{a_0}\) with (4), with the positive sign fixed by our mapping-torus convention.

*Surjectivity.* Set \(\lambda_{a_1}=w=(0,1,-2,0)\), \(\lambda_{a_2}=0\). Direct multiplication gives
\[
 w=(0,1,-2,0),\quad A_1w=(0,-2,1,1),\quad
 A_1^2w=(0,1,1,-1),\quad (I+A_1+A_1^2)w=0.
\]
The affine maps \((A_1,w)\) and \((A_2,0)\) therefore obey the finite-factor relations. The universal property of \(C_3*C_4\) gives an affine action, whose translation component is a lattice cocycle valued in \(K\). P007, with its proper-action, finite-stabilizer, slice and paracompact-quotient hypotheses verified in P011 and P012b, applied to \(K\otimes\mathbb R\), gives a smooth affine-equivariant \(h\). Reduction modulo \(\Lambda\) is linearly equivariant and hence yields an open translation. Its cusp cocycle is
\[
 \lambda_{a_0}=-M_0(w+A_1 0)=(0,-1,1,0),
 \qquad[\lambda_{a_0}]=(0,-1).
 \tag{17}
\]
Multiplying the cocycle and the section by any integer realizes every second coordinate.

To check descent with the actual affine action, a generator of shift \(v_i(r_i)/m_i\) has its two translated expressions differing by precisely \(\lambda_{a_i}\in\Lambda\). The same formula works on the entire upstairs neighbourhood of a finite fixed point; quotient covering charts therefore give a smooth map and inverse there. On real deck lifts the automorphism conjugates \(\widetilde a_i\) to \(t_{\lambda_{a_i}}\widetilde a_i\). Its power vector changes by \(\sum_{j=0}^{m_i-1}A_i^j\lambda_{a_i}\), which is zero by the cocycle relation for \(a_i^{m_i}=1\). Thus the vectors (9), including their signs, are unchanged. ∎

**P018 — Exact annular normalization of a zero-charge attachment; CHARGED.** Let a smooth translation \(\tau\) on a cusp collar have full defect \(\sigma=(0,b)\). There is a smooth global open translation whose restriction equals \(\tau\) on a prescribed slightly smaller compact annulus. Indeed P017 gives a global translation with the same class. Subtract its restriction from \(\tau\); P008 gives zero class for the difference, and P009 supplies a supported open translation equal to that difference near the chosen annulus. Composition gives the asserted exact agreement. In particular the equality of classes can always be upgraded to the equality of maps needed for gluing. There is no preferred choice of this map.

## The smooth recognition statement and its period decoration

**P019 — Domain of smooth LR; CHARGED definition.** Fix the native base, monodromy, signed character, conserved form, full periodic fan and directed edge marks of P011a, and the smooth atlases on open and cap pieces. Let \(O\) be the affine open quotient with finite vectors (9). Choose \(0<r_-<r_+<\rho\) within its common smooth cusp collar, let \(A\) be its compact mapping-torus section and \(e\) its end embedding, and put
\[
 O_{>r_-}=O\setminus e(A\times(0,r_-]),\qquad
 N_{<r_+}=\{y\in N_0:|h(y)|<r_+\}.
\]
An admitted annular assembly is the gluing of these two open manifolds along their **full** overlap \(r_-<|h|<r_+\) by
\[
 j_\tau=\tau\circ e\circ f_d^{-1}=\tau\circ j_0,
 \qquad j_0=e\circ f_d^{-1},
\]
where \(\tau\) is a smooth fibre translation on a neighbourhood of the closed annulus on which its formula is prescribed. An initially open annulus may first be replaced by a smaller one. The end closedness in P011/P015 makes \(O_{>r_-}\) open. P010a proves Hausdorffness, second countability and the smooth manifold assertion for this gluing; it also proves that shrinking to \(r_-<r'_-<r'_+<r_+\) preserves the completed manifold. Comparison maps agree exactly on the resulting overlap, with the prescribed shear retained on its neighbourhood. Their formulas may change at smaller radii no longer in the retained open piece.

The positive boundary defect is \(\sigma=(\ell,b)\) via (4) and (7). We admit the finite lift identifications of P012, the simultaneous shears of P015, open translations of P017–P018, zero-defect cutoff adjustments, and annular restrictions of P010–P010a. Each is required to transport the displayed integral data as specified. Preserving a retained chartwise map on the entire punctured cap or an entire original open inclusion is not part of this category.

**P019a — The signed native framing comparison; CHARGED.**
To identify the sign with the literal native framing, take the translation whose lift is
\[
 a_\ell(s)=\ell\left(s e_\gamma-\tfrac12s(s-1)e_\delta\right).
\]
It has defect \(\ell e_\gamma\), by (6). With \(\tau=e\circ s_\ell\circ e^{-1}\), the transition above reads \(j_\tau=e\circ s_\ell\circ f_d^{-1}\). Thus in the cap's collar coordinates it is the prescribed forward composition \(\varphi_0\circ s_\ell\); equivalently the two embeddings used in the native gluing are \(e\) and \(f_d\circ s_\ell^{-1}\), exactly `CuspCapData.shearedCollar`. Here \(\varphi_0\) is the cap-to-open reference attachment and \(f_d\) is the parametrization into the cap, so their directions must not be interchanged. This is a convention bridge, not a sign change.

**P019b — Charge of an arbitrary admitted attaching translation; CHARGED, with the FREE character and endpoint calculation.** For the admitted affine lifts, the signed deck character has values
\[
 \chi(t_\lambda)=12\gamma(\lambda),\qquad
 \chi(\widetilde a_1)=4,\qquad \chi(\widetilde a_2)=-3,
\]
independently of the residues. To see that it is a character, assign to an affine lift \(x\mapsto A_gx+d_g\) the number \(12\gamma_{\mathbb R}(d_g)\). The relation \(d_{gh}=d_g+A_gd_h\) and invariance of \(\gamma\) make this assignment additive. It is integer-valued on the generated deck group, because its values on the lattice translations and the finite lifts are the displayed integers. The equalities \(\gamma(v_i+r_i e_\delta)=\gamma(v_i)\) give the stated generator values. Consequently
\[
 \chi(\widetilde a_0)=-1,\qquad
 \widetilde a_0=(\widetilde a_1\widetilde a_2)^{-1}.
\]
Fix a radius in the overlap and let \(b(s)\) be a real lift of the attaching translation, with \(b(s+1)-M_0b(s)=\lambda\). The zero cap meridian in affine collar coordinates is \(x(s)=k_d(s)\). Its translated path is \(x(s)=k_d(s)+b(s)\), with endpoints
\[
 x(0)=b(0),\qquad x(1)=d+M_0b(0)+\lambda.
\]
Thus its positive deck element is \(t_\lambda\widetilde a_0\), up to harmless based conjugacy. Its signed charge is
\[
 p=\chi(t_\lambda\widetilde a_0)=12\gamma(\lambda)-1=12\ell-1.
 \tag{20}
\]
Changing the real lift adds \((I-M_0)\mu\) to \(\lambda\), and \(\gamma\) vanishes on that image. The formula therefore depends only on the full defect class and extracts exactly its first coordinate. The retained K4 N6 signed meridian/Euler convention identifies this with the native denominator-cleared charge; no vanishing of the second coordinate has been assumed and no all-attachments classification is imported.

Therefore \(p=-1\) forces \(\ell=0\). Under the forgetful condition \(|p|=1\), the other sign would require \(12\ell=2\), impossible integrally. No orientation bit or reorientation to \(p=+1\) is introduced. The full class \(\sigma\) is retained before quotienting; it is never replaced at extraction by its first coordinate.

**P020 — Smooth LR for translation attachments; CHARGED theorem.** Every admitted assembly of P019 with \(p=-1\) is orientation-preservingly diffeomorphic over the base to the retained zero-residue, zero-translation native smooth assembly. The diffeomorphism maps finite neighbourhoods to their specified counterparts and preserves local cusp divisor strata. More generally every admitted assembly reduces to zero residues and a translation representative of class \((\ell,0)\). For the allowed gauges just listed the resulting component classes are indexed by \(\ell\); the \(\ell=0\) part is one orbit.

*Proof.* The shears induce the identity on (7), since \(S_z\) only changes the fourth coordinate. Choose (11) and conjugate the open quotient by \(S_z\); use \(D_z\) on the cap. On a compact annulus (15) identifies the reference attachments exactly. For a translated attachment, transport its translation by \(S_z\); it remains a smooth fibre translation, with the same class \((\ell,b)\). Use the truncated pieces of P019 and, if needed, restrict them as in P010–P010a so that the overlap has compact closure inside the prescription region of (15). Require every later cutoff equality on a neighbourhood of this closure, and hence on the entire overlap. The maps therefore glue to a smooth diffeomorphism. This step does not try to glue the original open shear to \(D_z\) on all positive radii.

Next use the finite lift identification to replace the divisible residues by literal zero. P016 shows that its collar difference has zero full class; P009 corrects it on the gluing annulus. Thus we have zero residues and an attachment still of class \((\ell,b)\).

Choose any translation \(\tau_\ell\) with defect \((\ell,0)\), whose existence is P008. The difference from the present attachment has class \((0,b)\); P018 gives a global smooth open translation realizing that difference exactly on the overlap. More explicitly, if \(j_\tau=\tau\circ j_0\) and \(j_{\tau_\ell}=\tau_\ell\circ j_0\), choose the open map whose annular translation is \(\tau_\ell-\tau\). Then its composite with \(j_\tau\) is \(j_{\tau_\ell}\), so it glues with the identity on the cap. When \(p=-1\), P019b gives \(\ell=0\), and we take \(\tau_0\) to be the identity, obtaining the actual zero assembly.

Each elementary map preserves orientation: open translations have fibre derivative the identity, open shears have determinant one, and the cap map is transport through a smooth oriented family whose endpoint toric identification preserves orientation. They all fix the base. The finite assertions follow from P015–P017, and the divisor assertion from P006. Conversely the listed gauge operations preserve \(\ell\): shears act identically on (7), open translations change only the second coordinate, finite lift changes have zero class, and collar cutoffs have zero class. Thus \(\ell\) distinguishes the orbits of these specified operations. This is not a classification modulo all unlisted diffeomorphisms of the completed manifold. ∎

**P021 — Coupling to the fixed marked native period datum; CHARGED identity.** The selected C3 normalization has
\[
 \Pi(\tau,\mu,\beta_c)=
 \begin{pmatrix}6\mu&\tau&1&0\\\beta_c&\mu&0&1\end{pmatrix},
 \qquad \beta_c=\beta_0+c,
\]
with the retained logarithmic lift and admissible \(\operatorname{Im}c>-d_{\min}\). This is the **fixed marked native period datum** when discussing a selected object; no scalar replacement for it is used here. Multiplication of the first column gives the exact identity
\[
 \Pi(\tau,\mu,\beta_{c+z})S_z=\Pi(\tau,\mu,\beta_c).
 \tag{18}
\]
The last column is \((0,1)^{\mathsf t}\), so subtracting \(z\) times it cancels precisely the increase of \(z\) in the lower first entry; all other columns are unchanged. This proves
\[
 (r_1,r_2,c)\longmapsto(r_1-z,r_2+z,c+z).
 \tag{19}
\]
The kernel planes are transported by \(S_z\), and the integer change preserves the admissibility inequality because it is real. It preserves the exponential multiplicative period units associated with an integer addition but changes the retained logarithmic lift. The full holomorphic period germ remains retained; it is not replaced by its constant term.

In particular, normalizing residues at \(c\) gives \(c+z_0+12k\), \(k\in\mathbb Z\). On the zero-residue slice, the remaining shears change the lift by \(12\mathbb Z\), not by all integers. If the literal value of the marked \(c\) is required to stay fixed, (19) permits only \(z=0\). Thus P020 is a theorem in the smooth category specified above; it does not claim that arbitrary residues can be normalized while the entire literal marked period datum is held fixed. Formula (18) is a comparison between transported data, not a proof that a frozen frame equals its changed frame.

**P022 — Verdict and precise boundary of the conclusion.** A01 P024 is correct as the nonextension statement of P001. A03 Proposition 2.8 is correct under the full relative C5 hypotheses, interpreted as P006 and with annular gluing as P010, not as a pointwise punctured extension. A01 P022–P023 admit the smooth proof P007 and P017: finite stabilizers cause no obstruction because averaging supplies local affine fixed points. The cutoff step P018 completes the passage from a component calculation to an actual compatible gluing map. These establish decision 11's smooth LR for the explicitly defined translation-attachment category. The extra annular-equivalence convention in P001 is essential: the theorem would be false if it required the shear on the whole punctured cap.

There is no claim of holomorphic LR, no classification of arbitrary nontranslation attachments, no reconstruction of a fan from monodromy, no canonical coherent action by the chosen filled diffeomorphisms, and no claim of a smooth sphere endpoint. The analytic comparison remains the homeomorphism of C6 P032 over the native radial base relation; it is not used to assert smoothness of any map here. The affine identity (18) alone does not make the relative filled flow holomorphic. The accepted C5 N20 ordinary theorem is the sole filled-deformation input; its formal implementation is still a separate supplier. The independent review and the incorporated corrections are recorded in the acceptance header. Acceptance concerns this ordinary proof and does not certify its formal implementation.

## Source identification

The sources of native input, rather than authorities for the new proofs, are the accepted [cusp-fibre textbook](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FIBRE_TEXTBOOK.md), [C5 textbook](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_TEXTBOOK.md), and its [decomposition N20](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_DECOMPOSITION.md), together with the native modules listed in P011. The period formula in P021 is [C3 P028, P031–P032 and P036](~/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK.md), with its normalized frame also restated in C5 P019. The relative analytic comparison's category is [C6 P032](~/s6-notes/S6-W1-W4/CENTER_NATIVE_ANALYTIC_CENTER_TEXTBOOK.md). The statements audited were A01 P021–P024 and A03 Proposition 2.8 and (2.42); every claimed step beyond these explicitly stated inputs is proved above. The mapping-torus convention is stated directly, so no inverse-power convention from another library is silently imported.
