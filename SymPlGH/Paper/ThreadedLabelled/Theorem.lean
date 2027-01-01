module

public import SymPlGH.Paper.ThreadedLabelled.Rows
public import SymPlGH.Hardness.Sorted.ThreadPumpAtom

/-!
# The threaded gadget at every labelling of its terminals (Theorem 29.2)

Theorem 29.2 of the paper, with its closing paragraph. For a two-terminal value `F` and a
summand `j` with `F_j ≠ 0` there are a number `c₀ ≠ 0` and a function `T` of four bit vectors,
not zero and with algebraic values, such that `T` and its conjugate mirror image are the readings
at `j` of plane gadgets over the inserted equalities, and `T` satisfies one of the two clauses,
interleaved (legs `(x, t, y, b)`) or nested (legs `(x, t, t', y)`). Moreover, at every labelling
of the terminals: let `T'` be the value of the gadget of `T` on row indices with the third
coordinates of the two ends of the thread summed and nothing else, the terminals at labels
`(j₁, x, u₁)` and `(j₂, y, u₂)`, in one summand or in two. Then `T'` vanishes unless the leg `t`
has the summand `j₁` and the leg `b` the summand `j₁` (interleaved), respectively the leg `t'` the
summand `j₂` (nested); if they have, `T' = 0` unless the couplings of the two bit differences
agree, and `T' = c₀ F((j₁, x, u₁), (j₂, y, u₂))` at the two extreme sectors, with the same `c₀`.

In the formal statement the reading of the drawn gadget at the summand `blk` is
`(w₀ w₁) ^ c · T`, the private moments being normalized by the width; the identities of the
reading hold with the constant `C`, and those at every labelling with the constant
`(w₀ w₁) ^ c · C` of the same gadget (`exists_threadedAtom_labelled`). The two-terminal value is
the class reading `G` (on the classes, whose labels are the triples `(j, s, u)`), its reading at
the summand the compression `blockComp`, and the couplings of the bit differences are compared
through their weights `−log ρ`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadedLabelled

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadPumpAtom
open Channel PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Assembly
open PlanarHom.Boolean (Cube)
open Thread (CrossIdentity ParIdentity logWeight bxor)
open scoped ComplexConjugate

/-- The value of a drawn signature at colours of its ports: the weighted typed value of its
graph, with the phase moments of the charges at the private vertices. -/
def drawnValue {k e a b d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
    {S : Type} {tag : ι → S} {tables : Fin b → Matrix ι ι ℂ} {charge : Fin b → ℤ} {period : ℕ}
    {phaseMoment : Fin 2 → ℤ → ι → ℂ} {cube : Fin d ≃ Cube e}
    {σ : SymPlGH.Statement.Signature (Fin k → ℂ) d}
    (Dr : Pump.SignatureDrawing lab tag tables charge period phaseMoment cube σ)
    (X : Fin σ.arity → ι) : ℂ :=
  Pump.typedWeightedValue Dr.graph (fun ε => tables (Dr.kind ε)) tag Dr.sort
    (fun v => phaseMoment (Dr.side (.inr v))
      (MultiGraph.chargeDivergence Dr.graph (fun ε => charge (Dr.kind ε)) (.inr v))) X

section Labelled

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Interleaved order** `(x, t, y, b)`: the value at the terminals `c₁`, `c₂`, the legs `t`
and `b` at the labels `x_t`, `x_b` of a summand and a bit vector, summed over their third
coordinates. -/
def crossEnds (lab : ι ≃ Lab k e × Fin a) (V : (Fin 4 → ι) → ℂ) (c₁ c₂ : ι) (xt xb : Lab k e) :
    ℂ :=
  ∑ ut : Fin a, ∑ ub : Fin a, V ![c₁, lab.symm (xt, ut), c₂, lab.symm (xb, ub)]

/-- **Nested order** `(x, t, t', y)`: the value at the terminals `c₁`, `c₂`, the legs `t` and
`t'` at the labels `x_t`, `x_b`, summed over their third coordinates. -/
def parEnds (lab : ι ≃ Lab k e × Fin a) (V : (Fin 4 → ι) → ℂ) (c₁ c₂ : ι) (xt xb : Lab k e) :
    ℂ :=
  ∑ ut : Fin a, ∑ ub : Fin a, V ![c₁, lab.symm (xt, ut), lab.symm (xb, ub), c₂]

/-- **The interleaved clause at every labelling**: the terminals at `(j₁, x, u₁)` and
`(j₂, y, u₂)`, in one summand or in two, and `T'` the value `V` with the third coordinates of the
legs `t`, `b` summed. `T' = 0` unless `t` and `b` have the summand `j₁`; then `T' = 0` unless the
bit differences `t + x` and `b + x` have equal weights, and `T' = C · G` at `t = b = x` and at
`t = b = x + 1`. -/
structure CrossLabelIdentity (lab : ι ≃ Lab k e × Fin a) (w : Fin e → ℝ) (V : (Fin 4 → ι) → ℂ)
    (C : ℂ) (G : ι × ι → ℂ) : Prop where
  summand : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a) (jt : Fin k) (t : Fin e → Bool) (jb : Fin k) (b : Fin e → Bool),
    jt ≠ j₁ ∨ jb ≠ j₁ →
      crossEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (jt, t) (jb, b) = 0
  zero : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a) (t b : Fin e → Bool), weight w (bxor t x) ≠ weight w (bxor b x) →
      crossEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, t) (j₁, b) = 0
  pure_zero : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a),
      crossEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, x) (j₁, x) =
        C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))
  pure_one : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a),
      crossEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, fun i => !x i)
          (j₁, fun i => !x i) =
        C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))

/-- **The nested clause at every labelling**: as `CrossLabelIdentity`, with the legs `t`, `t'`.
`T' = 0` unless `t` has the summand `j₁` and `t'` the summand `j₂`; then `T' = 0` unless `t + x`
and `t' + y` have equal weights, and `T' = C · G` at `(t, t') = (x, y)` and at
`(t, t') = (x + 1, y + 1)`. -/
structure ParLabelIdentity (lab : ι ≃ Lab k e × Fin a) (w : Fin e → ℝ) (V : (Fin 4 → ι) → ℂ)
    (C : ℂ) (G : ι × ι → ℂ) : Prop where
  summand : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a) (jt : Fin k) (t : Fin e → Bool) (jb : Fin k) (t' : Fin e → Bool),
    jt ≠ j₁ ∨ jb ≠ j₂ →
      parEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (jt, t) (jb, t') = 0
  zero : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a) (t t' : Fin e → Bool), weight w (bxor t x) ≠ weight w (bxor t' y) →
      parEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, t) (j₂, t') = 0
  pure_zero : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a),
      parEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, x) (j₂, y) =
        C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))
  pure_one : ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k) (y : Fin e → Bool)
    (u₂ : Fin a),
      parEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, fun i => !x i)
          (j₂, fun i => !y i) =
        C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))

end Labelled

/-! ### The labelled identities of a threaded network -/

section Network

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]
  {O : Thread.OldRows ι} {h : ℕ} {H : Thread.History κ R h O.base}

theorem lbl_fullLo_r₁ (c₁ c₂ : ι) (ω : OuterFull R O κ) :
    Thread.lbl (lab := lab) (fullLo R O c₁ c₂ ω) O.r₁ = (lab c₁).1 := by
  simp [Thread.lbl, fullLo_r₁]

theorem lbl_fullLo_r₂ (c₁ c₂ : ι) (ω : OuterFull R O κ) :
    Thread.lbl (lab := lab) (fullLo R O c₁ c₂ ω) O.r₂ = (lab c₂).1 := by
  simp [Thread.lbl, fullLo_r₂]

/-- The ends of the thread at full labels, interleaved order: both hubs are `r₁`. -/
theorem ends_crossF (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₁)
    (c₁ c₂ : ι) : Thread.Ends H (fullLo (κ := κ) R O c₁ c₂) (lab c₁).1 (lab c₁).1 :=
  ⟨hT, fun ω => by rw [h0]; exact lbl_fullLo_r₁ c₁ c₂ ω,
    fun ω => by rw [hh]; exact lbl_fullLo_r₁ c₁ c₂ ω⟩

/-- The ends of the thread at full labels, nested order: the hubs are `r₁`, `r₂`. -/
theorem ends_parF (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₂)
    (c₁ c₂ : ι) : Thread.Ends H (fullLo (κ := κ) R O c₁ c₂) (lab c₁).1 (lab c₂).1 :=
  ⟨hT, fun ω => by rw [h0]; exact lbl_fullLo_r₁ c₁ c₂ ω,
    fun ω => by rw [hh]; exact lbl_fullLo_r₂ c₁ c₂ ω⟩

theorem pins_refl (c₁ c₂ : ι) (xt xb : Lab k e) (ut ub : Fin a) :
    (fun p => ThreadNet.pins (lab := lab) c₁ c₂ xt xb ut ub (Equiv.refl (Fin 4) p)) =
      ![c₁, lab.symm (xt, ut), c₂, lab.symm (xb, ub)] := by
  funext p; fin_cases p <;> rfl

theorem pins_swap (c₁ c₂ : ι) (xt xb : Lab k e) (ut ub : Fin a) :
    (fun p => ThreadNet.pins (lab := lab) c₁ c₂ xt xb ut ub (Equiv.swap (2 : Fin 4) 3 p)) =
      ![c₁, lab.symm (xt, ut), lab.symm (xb, ub), c₂] := by
  funext p; fin_cases p <;> rfl

/-- **The interleaved clause at every labelling, for a threaded network**: if the value `V` at
the ports, summed over the third coordinates of the thread ends, is `s` times the compressed
threaded tensor at full labels, and the class reading `G` is `c₀` times the compressed tensor of
the gadget at full labels, then `V` satisfies the interleaved clause with the constant
`s · A / c₀`, where `A = a ^ (h + 1) (k 2 ^ e) ^ h`. -/
theorem crossLabelIdentity (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (tw : Thread.Twist R Channel.anti)
    (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₁)
    (V : (Fin 4 → ι) → ℂ) (s c₀ : ℂ) (hc₀ : c₀ ≠ 0) (G : ι × ι → ℂ)
    (hV : ∀ c₁ c₂ xt xb, crossEnds lab V c₁ c₂ xt xb =
      s * Thread.compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb)
    (hG : ∀ c₁ c₂, G (c₁, c₂) = c₀ * Thread.compG H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O)) :
    CrossLabelIdentity lab (logWeight ρ) V
      (s * ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h / c₀)) G := by
  refine ⟨fun j₁ x u₁ j₂ y u₂ jt t jb b hne => ?_, fun j₁ x u₁ j₂ y u₂ t b hw => ?_,
    fun j₁ x u₁ j₂ y u₂ => ?_, fun j₁ x u₁ j₂ y u₂ => ?_⟩
  · have hE := ends_crossF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    rw [hV, compT_eq_zero_of_summand hE hne, mul_zero]
  · have hE := ends_crossF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    rw [hV, Thread.compT_zero hE, mul_zero]
    refine Thread.cubeT_ne_of_weight_ne hρ j₁ ?_
    rw [Thread.bxor_comm x b, Thread.bxor_comm x t]; exact hw.symm
  · have hE := ends_crossF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    have hp : Thread.compT H (fullW R O)
        (fullLo R O (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))) (fullCl R O) (j₁, x) (j₁, x) = _ :=
      Thread.compT_pure (σ := id) (Thread.Twist.copy R) (fun _ => rfl)
        (Thread.rigid_id hρ) hE (W := fullW R O) (clo := fullCl R O)
    rw [hV, hp, hG]
    field_simp
  · have hE := ends_crossF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    have hp := Thread.compT_pure (σ := Channel.anti) tw (fun _ => rfl)
      (Thread.rigid_anti hρ) hE (W := fullW R O) (clo := fullCl R O)
    rw [show Channel.anti ((j₁, x) : Lab k e) = (j₁, fun i => !x i) from rfl] at hp
    rw [hV, hp, hG]
    field_simp

/-- **The nested clause at every labelling, for a threaded network** (as
`crossLabelIdentity`). -/
theorem parLabelIdentity (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (tw : Thread.Twist R Channel.anti)
    (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₂)
    (V : (Fin 4 → ι) → ℂ) (s c₀ : ℂ) (hc₀ : c₀ ≠ 0) (G : ι × ι → ℂ)
    (hV : ∀ c₁ c₂ xt xb, parEnds lab V c₁ c₂ xt xb =
      s * Thread.compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb)
    (hG : ∀ c₁ c₂, G (c₁, c₂) = c₀ * Thread.compG H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O)) :
    ParLabelIdentity lab (logWeight ρ) V
      (s * ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h / c₀)) G := by
  refine ⟨fun j₁ x u₁ j₂ y u₂ jt t jb t' hne => ?_, fun j₁ x u₁ j₂ y u₂ t t' hw => ?_,
    fun j₁ x u₁ j₂ y u₂ => ?_, fun j₁ x u₁ j₂ y u₂ => ?_⟩
  · have hE := ends_parF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    rw [hV, compT_eq_zero_of_summand hE hne, mul_zero]
  · have hE := ends_parF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    rw [hV, Thread.compT_zero hE, mul_zero]
    refine cubeT_ne_of_weight_ne' hρ j₂ j₁ ?_
    rw [Thread.bxor_comm y t', Thread.bxor_comm x t]; exact hw.symm
  · have hE := ends_parF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    have hp : Thread.compT H (fullW R O)
        (fullLo R O (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))) (fullCl R O) (j₁, x) (j₂, y) = _ :=
      Thread.compT_pure (σ := id) (Thread.Twist.copy R) (fun _ => rfl)
        (Thread.rigid_id hρ) hE (W := fullW R O) (clo := fullCl R O)
    rw [hV, hp, hG]
    field_simp
  · have hE := ends_parF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
    simp only [Equiv.apply_symm_apply] at hE
    have hp := Thread.compT_pure (σ := Channel.anti) tw (fun _ => rfl)
      (Thread.rigid_anti hρ) hE (W := fullW R O) (clo := fullCl R O)
    rw [show Channel.anti ((j₁, x) : Lab k e) = (j₁, fun i => !x i) from rfl,
      show Channel.anti ((j₂, y) : Lab k e) = (j₂, fun i => !y i) from rfl] at hp
    rw [hV, hp, hG]
    field_simp

end Network

variable {l r : ℕ}

/-- **Theorem 29.2, at every labelling of the terminals.** For an exact table `t` of the sorted
edge (a two-terminal value, read at the classes as `G`) with nonzero reading at the summand
`blk`, there are a constant `C ≠ 0`, a function `T` of four bit vectors, not zero and with
algebraic values, and a plane drawn gadget `Dr` over the inserted equalities whose reading at
`blk` is `(w₀ w₁) ^ c · T`, such that either the interleaved clause holds, for `T` at the summand
`blk` (`CrossIdentity`) and for the value of `Dr` at every labelling of the terminals, the third
coordinates of the legs `t`, `b` summed (`CrossLabelIdentity`), or the nested clause holds in
the same two forms (`ParIdentity`, `ParLabelIdentity`), with the constants `C` and
`(w₀ w₁) ^ c · C`; and the conjugate mirror image of `T` is drawn. -/
theorem exists_threadedAtom_labelled (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) {κ : F.K} (hκ : κ ≠ 0)
    (hper : D.period = P.period) (hleft : D.leftClass = P.rowClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    {k e a : ℕ} (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (G : Fin P.order × Fin P.order → ℂ)
    (hG : ∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y))
    (hnz : blockComp lab blk G ≠ 0) (w : Fin 2 → ℕ) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0)
    (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    {b d : ℕ} (tables : Fin b → Matrix (Fin P.order) (Fin P.order) ℂ) (tk : Fin 4 → Fin b)
    (htK : tables (tk 0) = Matrix.of fun i j => F.complexEmbedding (D.core i j))
    (htC : tables (tk 1) = fun i j => conj (F.complexEmbedding (D.core i j)))
    (htT : tables (tk 2) = fun i j => if Rc.cls i = Rc.cls j then 1 else 0)
    (htB : tables (tk 3) = Pump.blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : Fin P.order → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (cube : Fin d ≃ Cube e)
    (mk : Fin b → Fin b) (hmkT : ∀ j, tables (mk (tk j)) = Pump.conjTable (tables (tk j)))
    (hmkC : ∀ j, charge (mk (tk j)) = -charge (tk j)) (sides : Fin b → Fin 2 × Fin 2)
    (hsd : ∀ j, sides (tk j) = stdSides j) (hsm : ∀ j, sides (mk (tk j)) = sides (tk j)) :
    ∃ (T : Cycles.Tensor e) (C : ℂ), C ≠ 0 ∧ (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) ∧
      (∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x))) ∧
      ∃ (c : ℕ) (sig : SymPlGH.Statement.Signature (Fin k → ℂ) d)
        (Dr : Pump.SignatureDrawing lab tag tables charge D.period (Pump.phaseMoment D w) cube sig)
        (har : sig.arity = 4),
        (∀ x : Fin sig.arity → Fin d,
          sig.table x blk = ((w 0 * w 1 : ℕ) : ℂ) ^ c * T (List.ofFn fun p => cube (x p))) ∧
        (∀ v, Dr.sort v = s₀) ∧ (∀ p, Dr.side (.inl p) = 0) ∧
        (∀ v : Dr.V, ∃ ε, Dr.graph.src ε = .inr v ∨ Dr.graph.dst ε = .inr v) ∧
        (∀ v : Dr.V, ∃ p, Relation.EqvGen
          (fun u u' => ∃ ε, Dr.graph.src ε = u ∧ Dr.graph.dst ε = u') (.inr v) (.inl p)) ∧
        (∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε)) ∧
        ((CrossIdentity (logWeight ρ) (fun x t y b => T [x, t, y, b]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            CrossLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G) ∨
          (ParIdentity (logWeight ρ) (fun x t t' y => T [x, t, t', y]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            ParLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G)) ∧
        AtomDrawn D w lab tag s₀ tables charge sides cube blk (Cycles.mirrorT T) := by
  classical
  have rowOnto : Function.Surjective P.rowClass := fun c => by
    have : 0 < Fintype.card {x // P.rowClass x = c} := P.row_card c ▸ P.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  -- the table is live
  have live : ∃ x y, t x y ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hnz
    have hG0 : G = 0 := by
      funext p
      obtain ⟨x, hx⟩ := rowOnto p.1
      obtain ⟨y, hy⟩ := rowOnto p.2
      have := hG x y
      rw [h0 x y, map_zero, hx, hy] at this
      exact this.symm
    rw [hG0, map_zero]
  obtain ⟨S, hdeg, hval, m, H, hH0, h0, π, hπ, M, hMinc, hMpc⟩ :=
    ThreadNetStart.exists_threadedMap_sorted Rc ht live (Pump.phaseMoment D w)
      ((w 0 * w 1 : ℕ) : ℂ) 0
  let O := S.oldRows (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0
  -- the class reading is a multiple of the class-level table
  let c0 : ℂ := F.complexEmbedding κ ^ Fintype.card S.E *
    ((w 0 : ℂ) ^ Fintype.card (Thread.GRows S.sort) * (w 1 : ℂ) ^ Fintype.card (Thread.GCols S.sort))
  have hc0 : c0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hκ)) (by simp [hw0, hw1])
  have hphys := Thread.physical_eq_classTable D scaled S w (by simp [hw0]) (by simp [hw1]) hdeg
    (by rw [hper])
  have hGCT : ∀ p, G p = c0 * (S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).classTable
      (K := fun a b => F.complexEmbedding (D.core a b))
      (fun v => O.weight (S.rowEq (.inr v)).val)
      (S.colWeight (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) p.1 p.2 := by
    intro p
    obtain ⟨x, hx⟩ := rowOnto p.1
    obtain ⟨y, hy⟩ := rowOnto p.2
    have e1 := hG x y
    rw [hval, Matrix.of_apply, hphys x y, hleft, hx, hy] at e1
    rw [← e1]
    simp only [c0, mul_assoc]
    rfl
  -- the compression is a multiple of the compressed tensor of the history
  have hcomp : ∀ x y, blockComp lab blk G (x, y) = c0 *
      Thread.compG H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) := by
    intro x y
    have e := Thread.GadgetNet.compG_initParts (R := Rc)
      (Γ := S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) H
      (fun v => O.weight (S.rowEq (.inr v)).val) _ hH0 (fun v => rfl) blk x y
    refine Eq.trans ?_ (congrArg (c0 * ·) e.symm)
    simp only [blockComp, LinearMap.coe_mk, AddHom.coe_mk, Thread.GadgetNet.classCompression,
      hGCT, Finset.mul_sum]
    rfl
  -- the values of the atom
  have hK : ∀ i j, (Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j ∈ algField :=
    fun i j => embedding_mem_algField F _
  have hKc : ∀ i j, conj ((Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j) ∈ algField :=
    fun i j => conj_mem_algField (hK i j)
  have hw : ∀ r c, O.weight r c ∈ algField := by
    intro r c
    simp only [O, Thread.SortedGadget.oldRows]
    split_ifs
    · exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
    · exact Subfield.zero_mem _
  have hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es := by
    rw [hH0]
    intro p hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, _, rfl⟩
  have hfld : ∀ col fld es, Thread.Part.trunk col fld es ∈ H.N 0 → ∀ c, fld c ∈ algField := by
    rw [hH0]
    intro col fld es hp c
    obtain ⟨c', -, he⟩ := List.mem_map.mp hp
    obtain ⟨-, h2, -⟩ := Thread.Part.trunk.inj he
    rw [← h2]
    exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
  -- the constants
  have hk : 0 < k := Fin.pos blk
  have ha : 0 < a := Fin.pos (lab ⟨0, P.order_pos⟩).2
  have hcc := Pump.thread_const_ne_zero (h := m) (e := e) ha hk
  obtain ⟨tw⟩ := Thread.Twist.exists_anti (R := Rc) hρ
  obtain ⟨⟨x₀, y₀⟩, hxy⟩ := Function.ne_iff.mp hnz
  have hg0 : Thread.compG H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
      (Thread.outerCl Rc O x₀ y₀) ≠ 0 := by
    intro e0; apply hxy; rw [hcomp, e0, mul_zero]; rfl
  have hC : (a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0 ≠ 0 := div_ne_zero hcc hc0
  -- the drawing hypotheses
  have hW : ((w 0 * w 1 : ℕ) : ℂ) ≠ 0 := by simp [hw0, hw1]
  obtain ⟨hr1, hr2, hrow, htrunk, hN0'⟩ := S.net_drawingHypotheses (R := Rc) (Pump.phaseMoment D w)
    hW 0 hdeg (period := D.period) (by rw [hper]) H hH0
  have hm0 : ∀ s, Pump.phaseMoment D w s 0 = fun _ => ((w 0 * w 1 : ℕ) : ℂ) :=
    fun s => Pump.phaseMoment_zero D w hwid s
  -- the class reading at full labels
  have hcompF : ∀ c₁ c₂, G (c₁, c₂) = c0 *
      Thread.compG H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) := by
    intro c₁ c₂
    rw [hGCT (c₁, c₂)]
    congr 1
    exact (GadgetNet.compG_initPartsF (R := Rc)
      (Γ := S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) H
      (fun v => O.weight (S.rowEq (.inr v)).val) _ hH0 (fun v => rfl) c₁ c₂).symm
  rcases hπ with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · -- interleaved order
    let T := Pump.threadedAtomCross H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.crossIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_cross M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomCross_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    have hCI : CrossIdentity (logWeight ρ) (fun x t y b => T [x, t, y, b])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      refine ⟨fun x t y b hw' => hI.zero x t y b hw', fun x y => ?_, fun x y => ?_⟩
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, x) (blk, x) = _
        rw [hI.pure_zero x y, hcomp]
        field_simp
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !x i) = _
        rw [hI.pure_one x y, hcomp]
        field_simp
    have hV : ∀ c₁ c₂ xt xb, crossEnds lab
        (fun X => drawnValue Dr fun p => X (Fin.cast (rfl : 4 = 4) p)) c₁ c₂ xt xb =
        ((w 0 * w 1 : ℕ) : ℂ) ^ Fintype.card M.W *
          Thread.compT H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) xt xb := by
      intro c₁ c₂ xt xb
      unfold crossEnds
      simp_rw [← pins_refl]
      exact ThreadNet.valueF M.net tables tk htK htC htT htB tag s₀ htag _ _
        (Pump.weight_eq M tk charge chK chC chT chB (Pump.phaseMoment D w) 0 _ hm0 hrow htrunk hN0')
        c₁ c₂ xt xb
    have hCL := crossLabelIdentity hρ tw M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    refine ⟨T, _, hC, ⟨![x₀, x₀, y₀, x₀], ?_⟩, fun x => ?_, Fintype.card M.W, _, Dr, rfl,
      fun x => rfl, fun v => rfl, hside, hinc, hMpc, hsdr, Or.inl ⟨hCI, ?_⟩,
      atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, x₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · exact hCL
  · -- nested order
    let T := Pump.threadedAtomPar H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.parIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_par M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomPar_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    have hPI : ParIdentity (logWeight ρ) (fun x t t' y => T [x, t, t', y])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      refine ⟨fun x t t' y hw' => hI.zero x t t' y hw', fun x y => ?_, fun x y => ?_⟩
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, x) (blk, y) = _
        rw [hI.pure_zero x y, hcomp]
        field_simp
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !y i) = _
        rw [hI.pure_one x y, hcomp]
        field_simp
    have hV : ∀ c₁ c₂ xt xb, parEnds lab
        (fun X => drawnValue Dr fun p => X (Fin.cast (rfl : 4 = 4) p)) c₁ c₂ xt xb =
        ((w 0 * w 1 : ℕ) : ℂ) ^ Fintype.card M.W *
          Thread.compT H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) xt xb := by
      intro c₁ c₂ xt xb
      unfold parEnds
      simp_rw [← pins_swap]
      exact ThreadNet.valueF M.net tables tk htK htC htT htB tag s₀ htag _ _
        (Pump.weight_eq M tk charge chK chC chT chB (Pump.phaseMoment D w) 0 _ hm0 hrow htrunk hN0')
        c₁ c₂ xt xb
    have hPL := parLabelIdentity hρ tw M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    refine ⟨T, _, hC, ⟨![x₀, x₀, y₀, y₀], ?_⟩, fun x => ?_, Fintype.card M.W, _, Dr, rfl,
      fun x => rfl, fun v => rfl, hside, hinc, hMpc, hsdr, Or.inr ⟨hPI, ?_⟩,
      atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, y₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · exact hPL

end SymPlGH.Paper.ThreadedLabelled
