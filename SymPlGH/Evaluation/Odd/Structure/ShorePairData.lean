module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSideCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideOpp
public import SymPlGH.Evaluation.Odd.Fine.SeedTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two shores of a support pair over a code family (Lemma 15.16)

Lemma 15.16 (one wire `W` is used, with the same seed and duality at both shores; the same steps on the other
shore, and the source identification of `W` with `F(V_(R,-1))`), Theorem 15.11, Theorem 44.3 and Section 44, over a
code family in which the two outer codes are the sorts `e false`, `e true` with the copied points `pt` (Lemma 15.17).

* `ShoreSide.withS`: a side with its own code renamed along an equality, the same data;
* `ShoreSide.Mirror L`: **the data of the mirror shore on the carriers of the shore `L`**: its fine carrier, wire and
  dual wire, with host factor the neutral carrier `N` of `L` and neutral carrier the host factor `A` of `L`, so that
  `A_L` and `A_R` are shared on the nose; `ShoreSide.mirrorSide L m` is the mirror shore as a side;
* `sourceActMat`, `sourceCompMat`: the action `y ↦ U diag(y) U^*` of `A_R` on `V` through a source `U`, and its
  composite with the class action of the fine classes (Lemma 15.16: `G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y`);
* `ShorePair F e pt q`: **the two shores of a support pair**: the left shore (own code `e true`), the mirror shore on
  its carriers, the readers and the corner data of both, the source identification `H : V_(R,-1) → V`,
  `conj H : V_(R,1) → Vᵛ` (unitary up to `q^(1/2)`, carrying the mirror seed to the seed), the coproducts of `A_R`
  into the mirror wire, the conjugate chart `G'_L` with its isometry and unit, the chart identity, and the facts of
  the two outer codes at their copied points that the charts of Theorem 44.3 read: the counts of `Vᵛ ⊗ V` at the point
  of
  `O_R`, the blocks into the points (diagonal, or of constant diagonal `|S| / q`, `|T| / q`, in the coordinates of
  `V`, of `U` and of `Ū`), and the traces at the cells;
* `ShorePair.L`, `ShorePair.R`: the two shores as sides, with own codes `e true`, `e false` on the nose; the left and
  right positions `z^L_l`, `z^R_r` of the slots, the cells `z_c = z^R_r z^L_l`;
* `ShorePair.srcWire`: **the source identification** `u = q^(-1/2) F(H) : W' → W` of the mirror wire with the wire, a
  unitary bimodule map carrying the mirror seed to the seed (Section 44).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **A side with its own code renamed along an equality**: the same carriers, matrices and seed. -/
abbrev ShoreSide.withS (σ : ShoreSide F e pt q) (b : Bool) (h : σ.s = b) : ShoreSide F e pt q :=
  { σ with
    s := b
    D_lit := by subst h; exact σ.D_lit
    D_opp := by subst h; exact σ.D_opp
    N_opp := by subst h; exact σ.N_opp
    host_point := by subst h; exact σ.host_point
    trace_W := by subst h; exact σ.trace_W
    trace_E := by subst h; exact σ.trace_E
    diag_W := by subst h; exact σ.diag_W
    diag_N := by subst h; exact σ.diag_N }

/-- **The mirror shore on the carriers of a shore** (Lemma 15.16): the data of the shore of the other
outer code, whose host factor is the neutral carrier `N` of the given shore and whose neutral carrier is its host
factor `A` (`A_L` and `A_R` exchange their roles). -/
structure ShoreSide.Mirror (L : ShoreSide F e pt q) where
  S : Finset (Fin q)
  [nonemptyS : Nonempty S]
  [classes : Nonempty (Fin (Fintype.card (Fin q) / S.card))]
  card_mul : (S.card : ℂ) * ((Fintype.card (Fin q) / S.card : ℕ) : ℂ) = q
  D : F.Carrier S
  W : F.Carrier (Fin q)
  Wv : F.Carrier (Fin q)
  D_magic : ∀ t, CarrierMagic (D.pass t)
  D_rowUnit : ∀ t, CarrierRowUnit (D.pass t)
  D_lit : ∀ a b, passageBlock (D.pass (e (!L.s))) a b = if a = b then 1 else 0
  D_opp : ∀ y, passageBlock (D.pass (e (!(!L.s)))) y (pt (!(!L.s))) = if y = pt (!(!L.s)) then 1 else 0
  N_opp : ∀ y, passageBlock (L.A.pass (e (!(!L.s)))) y (pt (!(!L.s))) = if y = pt (!(!L.s)) then 1 else 0
  r : Matrix (S × S) (S × S) ℂ
  sm : Matrix (Fin q × S) (S × Fin q) ℂ
  u : Matrix (S × Fin q) (Fin q × S) ℂ
  r_hom : Carrier.Hom (D.tensor D) (D.tensor D) r
  s_hom : Carrier.Hom (D.tensor L.N) (L.N.tensor D) sm
  u_hom : Carrier.Hom (L.N.tensor D) (D.tensor L.N) u
  laws : SHostMatrixLaws (coordinateCopy (C := S))ᴴ (coordinateCopy (C := Fin q))ᴴ (onesCol S) (onesCol (Fin q))
    r sm u
  hostMul_hom : Carrier.Hom ((D.tensor L.N).tensor (D.tensor L.N)) (D.tensor L.N)
    (Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ)
  host_sdf : SpecialDaggerFrobeniusMatrix
    (Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ) (onesCol (S × Fin q)) 1
  host_rowUnit : ∀ t, CarrierRowUnit ((D.tensor L.N).pass t)
  host_point : ∀ y, passageBlock ((D.tensor L.N).pass (e (!L.s))) y (pt (!L.s)) =
    if y = pt (!L.s) then 1 else 0
  g : Matrix (Fin q × Fin q) (S × Fin q) ℂ
  chart_hom : Carrier.Hom (D.tensor L.N) (W.tensor Wv) g
  chart_iso : gᴴ * g = 1
  chart_mul : g * Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ =
    (chartUnitScale (Fin q) S)⁻¹ • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) * (g ⊗ₖ g))
  chart_unit : g * onesCol (S × Fin q) =
    chartUnitScale (Fin q) S • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  scale_ne : chartUnitScale (Fin q) S ≠ 0
  scale_normSq : star (chartUnitScale (Fin q) S) * chartUnitScale (Fin q) S = (S.card : ℂ)
  cap_hom : Carrier.Hom (Wv.tensor W) (Carrier.unitC _) (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)
  cup_hom : Carrier.Hom (Carrier.unitC _) (W.tensor Wv) (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  trace_W : ∀ b, (passageBlock (W.pass (e (!L.s))) b (pt (!L.s))).trace = (S.card : ℂ)
  trace_E : ∀ b, (passageBlock ((W.tensor Wv).pass (e (!L.s))) b (pt (!L.s))).trace =
    (Fintype.card (S × Fin q) : ℂ)
  diag_W : ∀ b y, passageBlock (W.pass (e (!L.s))) b (pt (!L.s)) y y =
    ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹
  diag_N : ∀ b y, star (passageBlock (L.A.pass (e (!L.s))) (pt (!L.s)) b y y) =
    ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹
  rightAct_hom : Carrier.Hom (W.tensor L.A) W (coordinateCopy (C := Fin q))ᴴ
  leftAct_hom : Carrier.Hom (L.A.tensor W) W (coordinateCopy (C := Fin q))ᴴ
  w : Matrix (Fin q) Unit ℂ
  w_literal : Carrier.Literal W w
  w_norm : (wᴴ * w) () () = 1
  t : Matrix (S × Fin q) Unit ℂ
  t_hom : Carrier.Hom (Carrier.unitC _) (D.tensor L.N) t
  chart_t : g * t = (w ⊗ₖ w.map star) * (Carrier.rightUnitorMat Unit)ᴴ
  t_keep : Carrier.assocMat S (Fin q) S * ((1 : Matrix S S ℂ) ⊗ₖ sm) * (Carrier.assocMat S S (Fin q))ᴴ *
      (r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * Carrier.assocMat S S (Fin q) * ((1 : Matrix S S ℂ) ⊗ₖ t) =
    (t ⊗ₖ (1 : Matrix S S ℂ)) * ((Carrier.leftUnitorMat S)ᴴ * Carrier.rightUnitorMat S)

attribute [instance] ShoreSide.Mirror.nonemptyS ShoreSide.Mirror.classes

/-- **The mirror shore as a side**: the own code is the other outer code, the host factor is `N` of the given shore and
the neutral carrier is its `A`. -/
abbrev ShoreSide.mirrorSide (L : ShoreSide F e pt q) (m : L.Mirror) : ShoreSide F e pt q where
  flips := L.flips
  s := !L.s
  S := m.S
  card_mul := m.card_mul
  D := m.D
  A := L.N
  W := m.W
  Wv := m.Wv
  N := L.A
  D_magic := m.D_magic
  D_rowUnit := m.D_rowUnit
  A_magic := L.N_magic
  A_rowUnit := L.N_rowUnit
  N_magic := L.A_magic
  N_rowUnit := L.A_rowUnit
  D_lit := m.D_lit
  D_opp := m.D_opp
  N_opp := m.N_opp
  r := m.r
  sm := m.sm
  u := m.u
  r_hom := m.r_hom
  s_hom := m.s_hom
  u_hom := m.u_hom
  laws := m.laws
  hostMul_hom := m.hostMul_hom
  host_sdf := m.host_sdf
  host_rowUnit := m.host_rowUnit
  host_point := m.host_point
  g := m.g
  chart_hom := m.chart_hom
  chart_iso := m.chart_iso
  chart_mul := m.chart_mul
  chart_unit := m.chart_unit
  scale_ne := m.scale_ne
  scale_normSq := m.scale_normSq
  cap_hom := m.cap_hom
  cup_hom := m.cup_hom
  trace_W := m.trace_W
  trace_E := m.trace_E
  diag_W := m.diag_W
  diag_N := m.diag_N
  rightAct_hom := m.rightAct_hom
  leftAct_hom := m.leftAct_hom
  w := m.w
  w_literal := m.w_literal
  w_norm := m.w_norm
  t := m.t
  t_hom := m.t_hom
  chart_t := m.chart_t
  t_keep := m.t_keep

/-- **The action of `A_R` on `V` through a source `U`** (`y ↦ U diag(y) U^*`): the uncurry of `(U ⊗ Ū) Δ` against the
cap of `V`. -/
abbrev sourceActMat (U : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q × Fin q) ℂ :=
  Carrier.rightUnitorMat (Fin q) * (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
    (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)) *
    ((Carrier.assocMat (Fin q) (Fin q) (Fin q))ᴴ *
      (((U ⊗ₖ U.map star) * coordinateCopy (C := Fin q)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))

/-- **The composite action of `D ⊗ A_R` on `V`**: the class action of the fine classes after the action through `U`,
`(d ⊗ y) v ↦ P_d (Q_y v)`. -/
abbrev sourceCompMat {S : Finset (Fin q)} (cls : Fin q → S) (U : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q) ((S × Fin q) × Fin q) ℂ :=
  classAct cls * (((1 : Matrix S S ℂ) ⊗ₖ sourceActMat U) * (Carrier.assocMat S (Fin q) (Fin q))ᴴ)

/-- **The two shores of a support pair over a code family** (Lemma 15.16; Theorem 15.11; Theorem 44.3, Section 44): the
left shore (own code `e true`), the mirror shore on its carriers,
the readers and the corner data of both shores, the source identification of the mirror wire with the wire, the
coproducts of `A_R` into the mirror wire, the conjugate chart, the chart identity, and the facts of the outer codes at
their copied points read by the charts. -/
structure ShorePair (F : CodeFamily σ') (e : Bool → σ') (pt : ∀ b, F.X (e b)) (q : ℕ) where
  /-- The left shore: own code `e true`, fine carrier `D_L`, host factor `A_R`, wire `V`, `Vᵛ`, neutral carrier
  `A_L`. -/
  left : ShoreSide F e pt q
  left_s : left.s = true
  /-- The mirror shore on the carriers of the left shore: `D_R`, `V_(R,-1)`, `V_(R,1)`. -/
  mirror : (left.withS true left_s).Mirror
  leftOpp : (left.withS true left_s).Opp
  leftCorner : (left.withS true left_s).Corner
  rightOpp : ((left.withS true left_s).mirrorSide mirror).Opp
  rightCorner : ((left.withS true left_s).mirrorSide mirror).Corner
  /-- The source identification `H : V_(R,-1) → V`, `conj H : V_(R,1) → Vᵛ`, unitary up to `q^(1/2)`, carrying the
  mirror seed to the seed (Lemma 15.16). -/
  src : Matrix (Fin q) (Fin q) ℂ
  src_hom : Carrier.Hom mirror.W left.W src
  srcv_hom : Carrier.Hom mirror.Wv left.Wv (src.map star)
  src_unitary : (hadamardClassScale (Fin q) • src)ᴴ * (hadamardClassScale (Fin q) • src) = 1
  src_counitary : (hadamardClassScale (Fin q) • src) * (hadamardClassScale (Fin q) • src)ᴴ = 1
  src_seed : (hadamardClassScale (Fin q) • src) * mirror.w = left.w
  /-- The coproducts of `A_R` into the mirror wire. -/
  copyWWv_hom : Carrier.Hom left.A (mirror.W.tensor mirror.Wv) (coordinateCopy (C := Fin q))
  copyWvW_hom : Carrier.Hom left.A (mirror.Wv.tensor mirror.W) (coordinateCopy (C := Fin q))
  /-- The conjugate chart `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V` (the source `conj H`), isometric, with the unit of the host
  read as `a^(1/2)` times the identity (Lemma 15.16, at `s = -1`). -/
  gc : Matrix (Fin q × Fin q) (left.S × Fin q) ℂ
  gc_iso : gcᴴ * gc = 1
  gc_unit : gc * onesCol (left.S × Fin q) =
    chartUnitScale (Fin q) left.S • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  /-- The counts of `Vᵛ ⊗ V` at the copied point of `O_R` (Lemma 15.16 for `Wᵛ W`). -/
  trace_Ev : ∀ b, (passageBlock ((left.Wv.tensor left.W).pass (e true)) b (pt true)).trace =
    (Fintype.card (left.S × Fin q) : ℂ)
  /-- **The chart identity** `G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y` (Lemma 15.16) with `U = q^(-1/2) H`. -/
  chart_curry : left.g = chartUnitScale (Fin q) left.S •
    ((sourceCompMat leftCorner.cls (hadamardClassScale (Fin q) • src) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      (Carrier.assocMat (left.S × Fin q) (Fin q) (Fin q) *
        (((1 : Matrix (left.S × Fin q) (left.S × Fin q) ℂ) ⊗ₖ
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) *
          (Carrier.rightUnitorMat (left.S × Fin q))ᴴ)))
  /-- The blocks of `O_L` into its point on `V` and `Vᵛ` are diagonal (Theorem 15.11, Section 44). -/
  W_leftBlock_out_offDiag : ∀ x a b, a ≠ b → passageBlock (left.W.pass (e false)) (pt false) x a b = 0
  Wv_leftBlock_out_offDiag : ∀ x a b, a ≠ b → passageBlock (left.Wv.pass (e false)) (pt false) x a b = 0
  /-- The blocks of `O_R` into its point on `V` and `Vᵛ` have the diagonal `|S| / q` (Section 15). -/
  W_rightBlock_out_diag : ∀ x y, passageBlock (left.W.pass (e true)) (pt true) x y y =
    (left.S.card : ℂ) * (q : ℂ)⁻¹
  Wv_rightBlock_out_diag : ∀ x y, passageBlock (left.Wv.pass (e true)) (pt true) x y y =
    (left.S.card : ℂ) * (q : ℂ)⁻¹
  /-- In the coordinates `U` on `V` and `Ū` on `Vᵛ`: the blocks of `O_R` into its point are diagonal, those of `O_L`
  into its point have the diagonal `|T| / q` (Theorem 44.3 for `N'`, Theorem 15.11 at the mirror shore). -/
  conjU_W_rightBlock_offDiag : ∀ x a b, a ≠ b →
    ((hadamardClassScale (Fin q) • src)ᴴ * passageBlock (left.W.pass (e true)) (pt true) x *
      (hadamardClassScale (Fin q) • src)) a b = 0
  conjU_W_leftBlock_diag : ∀ x y,
    ((hadamardClassScale (Fin q) • src)ᴴ * passageBlock (left.W.pass (e false)) (pt false) x *
      (hadamardClassScale (Fin q) • src)) y y = (mirror.S.card : ℂ) * (q : ℂ)⁻¹
  conjUbar_Wv_rightBlock_offDiag : ∀ x a b, a ≠ b →
    (((hadamardClassScale (Fin q) • src).map star)ᴴ * passageBlock (left.Wv.pass (e true)) (pt true) x *
      (hadamardClassScale (Fin q) • src).map star) a b = 0
  conjUbar_Wv_leftBlock_diag : ∀ x y,
    (((hadamardClassScale (Fin q) • src).map star)ᴴ * passageBlock (left.Wv.pass (e false)) (pt false) x *
      (hadamardClassScale (Fin q) • src).map star) y y = (mirror.S.card : ℂ) * (q : ℂ)⁻¹
  /-- The traces of the blocks of `V` at the cells: `Tr(ρ^R_x ρ^L_y) = |S| |T| / q` out of and into the two points
  (Lemma 15.16). -/
  trace_W_cellBlocks : ∀ b₁ b₂, (passageBlock (left.W.pass (e true)) b₁ (pt true) *
    passageBlock (left.W.pass (e false)) b₂ (pt false)).trace = (left.S.card : ℂ) * mirror.S.card * (q : ℂ)⁻¹
  trace_W_cellReaders : ∀ x y, (passageBlock (left.W.pass (e false)) (pt false) x *
    passageBlock (left.W.pass (e true)) (pt true) y).trace = (left.S.card : ℂ) * mirror.S.card * (q : ℂ)⁻¹

namespace ShorePair

variable (P : ShorePair F e pt q)

/-- **The left shore** with its own code `e true` on the nose. -/
abbrev L : ShoreSide F e pt q := P.left.withS true P.left_s

/-- **The mirror shore** (Lemma 15.16): own code `e false`, host factor `A_L`, neutral carrier `A_R`. -/
abbrev R : ShoreSide F e pt q := P.L.mirrorSide P.mirror

/-- The normalized source `U = q^(-1/2) H`. -/
abbrev srcU : Matrix (Fin q) (Fin q) ℂ := hadamardClassScale (Fin q) • P.src

variable (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)

/-! ### The positions -/

/-- **The left positions** `z^L_l`: the positions of the copied point of `O_L` at the slots of sort `e false`. -/
abbrev leftPosS (l : Fin (F.slotCount O.sort (e false))) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  P.L.posS O hV false l

/-- **The right positions** `z^R_r`: the positions of the copied point of `O_R` at the slots of sort `e true`. -/
abbrev rightPosS (j : Fin (F.slotCount O.sort (e true))) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  P.L.posS O hV true j

/-- The left positions are orthogonal idempotents. -/
theorem leftPosS_comp (l l' : Fin (F.slotCount O.sort (e false))) :
    P.leftPosS O hV l ≫ P.leftPosS O hV l' = if l = l' then P.leftPosS O hV l else 0 :=
  O.unitPos_slotAt_comp hV (P.left.flips false) l l'

/-- The right positions are orthogonal idempotents. -/
theorem rightPosS_comp (j j' : Fin (F.slotCount O.sort (e true))) :
    P.rightPosS O hV j ≫ P.rightPosS O hV j' = if j = j' then P.rightPosS O hV j else 0 :=
  O.unitPos_slotAt_comp hV (P.left.flips true) j j'

/-- The left positions are idempotent. -/
theorem leftPosS_idem (l : Fin (F.slotCount O.sort (e false))) :
    P.leftPosS O hV l ≫ P.leftPosS O hV l = P.leftPosS O hV l := by
  rw [P.leftPosS_comp O hV l l]
  simp

/-- The right positions are idempotent. -/
theorem rightPosS_idem (j : Fin (F.slotCount O.sort (e true))) :
    P.rightPosS O hV j ≫ P.rightPosS O hV j = P.rightPosS O hV j := by
  rw [P.rightPosS_comp O hV j j]
  simp

/-- The left positions sum to the identity. -/
theorem sum_leftPosS : ∑ l, P.leftPosS O hV l = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))) :=
  O.sum_unitPos_slotAt hV (P.left.flips false)

/-- The right positions sum to the identity. -/
theorem sum_rightPosS : ∑ j, P.rightPosS O hV j = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))) :=
  O.sum_unitPos_slotAt hV (P.left.flips true)

/-- The corner element `z^R_r z^L_l` of the cell `c = (l, r)`: the position of the left shore at the slot `r` times
that of the mirror shore at the slot `l`. -/
abbrev cellPos (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) : cornerAlg hV :=
  P.L.pos O hV (F.slotAt O.sort (e true) c.2) * P.R.pos O hV (F.slotAt O.sort (e false) c.1)

/-- The cell positions are central. -/
theorem cellPos_central (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true)))
    (b : cornerAlg hV) : P.cellPos O hV c * b = b * P.cellPos O hV c := by
  unfold cellPos
  rw [mul_assoc, P.R.pos_central O hV _ b, ← mul_assoc, P.L.pos_central O hV _ b, mul_assoc]

/-- **`z_c = z^L_l z^R_r` is the central element `z^R_r z^L_l` of the corner.** -/
theorem leftPosS_comp_rightPosS (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) :
    P.leftPosS O hV c.1 ≫ P.rightPosS O hV c.2 =
      BimCat.centralUnit (P.cellPos O hV c) (P.cellPos_central O hV c) := by
  unfold leftPosS rightPosS ShoreSide.posS OuterOpening.unitPos
  rw [BimCat.centralUnit_comp]
  rfl

/-- **The constant of the rank statements**, `|S| |T| / q`, is nonzero. -/
theorem cellScale_ne : (P.left.S.card : ℂ) * P.mirror.S.card * (q : ℂ)⁻¹ ≠ 0 := by
  obtain ⟨a⟩ := P.left.nonemptyS
  obtain ⟨b⟩ := P.mirror.nonemptyS
  have hS : (P.left.S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, a.2⟩)
  have hT : (P.mirror.S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, b.2⟩)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.pos.ne'
  exact mul_ne_zero (mul_ne_zero hS hT) (inv_ne_zero hq)

/-! ### The source identification of the mirror wire with the wire -/

variable (hp : V * Vᴴ ∈ O.res.refAlg) (pR1 : CPass O.res V P.R.W) (pL1 : CPass O.res V P.L.W)

/-- **The seed of the mirror wire** `W' = F(V_(R,-1))`. -/
abbrev shoreSeedR : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res P.R.W hV hp pR1).letter :=
  P.R.shoreSeed O hV hp pR1

/-- **The source identification** `u = q^(-1/2) F(H) : W' → W` (Lemma 15.16). -/
abbrev srcWire : (carrierData O.res P.R.W hV hp pR1).letter ⟶ (carrierData O.res P.L.W hV hp pL1).letter :=
  carrierHom O.res hV hp (P.src_hom.smul (hadamardClassScale (Fin q))) pR1 pL1

/-- The source identification is an isometry. -/
theorem srcWire_iso :
    P.srcWire O hV hp pR1 pL1 ≫ BimCat.adj (P.srcWire O hV hp pR1 pL1) = 𝟙 _ := by
  change P.srcWire O hV hp pR1 pL1 ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (P.srcWire O hV hp pR1 pL1) = 𝟙 _
  rw [adj_carrierHom, carrierHom_comp,
    carrierHom_congr O.res hV hp _ (Carrier.Hom.id P.R.W) P.src_unitary, carrierHom_id]

/-- The source identification is a coisometry. -/
theorem srcWire_coiso :
    BimCat.adj (P.srcWire O hV hp pR1 pL1) ≫ P.srcWire O hV hp pR1 pL1 = 𝟙 _ := by
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (P.srcWire O hV hp pR1 pL1) ≫
      P.srcWire O hV hp pR1 pL1 = 𝟙 _
  rw [adj_carrierHom, carrierHom_comp,
    carrierHom_congr O.res hV hp _ (Carrier.Hom.id P.L.W) P.src_counitary, carrierHom_id]

/-- **The source identification carries the mirror seed to the seed**: `v' u = v`. -/
theorem shoreSeedR_srcWire :
    P.shoreSeedR O hV hp pR1 ≫ P.srcWire O hV hp pR1 pL1 = P.L.shoreSeed O hV hp pL1 := by
  have pU : CPass O.res V (Carrier.unitC F) := passesCarrier_unitC O.res hV hp
  have hφR : Carrier.Hom (Carrier.unitC _) P.R.W P.R.w := (Carrier.hom_state_iff P.R.W P.R.w).mpr P.R.w_literal
  have hφL : Carrier.Hom (Carrier.unitC _) P.L.W P.L.w := (Carrier.hom_state_iff P.L.W P.L.w).mpr P.L.w_literal
  unfold shoreSeedR ShoreSide.shoreSeed OuterOpening.wireSeed
  rw [← unit_seed_comp_carrierHom O.res hV hp hφR pU pR1, ← unit_seed_comp_carrierHom O.res hV hp hφL pU pL1,
    Category.assoc, carrierHom_comp]
  congr 1
  exact carrierHom_congr O.res hV hp _ _ P.src_seed _ _

end ShorePair

end SymPlGH.Evaluation.Odd
