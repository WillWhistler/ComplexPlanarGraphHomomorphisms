module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RepSem
public import SymPlGH.Decision.Compile.Bal.OrdPal.ReplicaTables
public import SymPlGH.Decision.Compile.Bal.OddPal.TypedTwoPort
public import SymPlGH.Evaluation.Ordinary.FramePlace

/-!
# The native decoding of the ordinary branch at the frame

Section 43 (the concrete category over the pointed regular frame, in the ambient of the frame
with its extras; every vector returned at the tested `A` boundaries belongs to the native span), with
Lemma 41.2 (the mixed replica tables are the mixed replicas `∏_i σ_{λ_i}(f(x_i))` of the original tables over
`ℚ(ζ_l)`) and Section 17 (the maps of the ambient are class tables of plane gadgets).

The frame category of the replica lift `L_r` reads its maps in the ambient of the frame (`frameAlph`). At the tested
word `A A` the decoding identity of the frame category gives, for every leaf, the decoded value of a map read as `M`
as the state `C u` of the ambient at `A A` (the closure `C` of the map applied to the class chart `u` of the leaf
column), read at the classes of the replica tuples (`OrdFrameDecode`). Every diagram of the ambient is zero or a
placed rectangle of the class library (`frameAlph_placedOrZero`); a placed state at `A A` is a class pullback of a
two-mark value of the lift, hence a multiple of the mixed replica of a field representative of a native class table
(`replica_classTable`, `mem_ordNative_of_classTable`; the replica matrix is the digit product of the powers of the
normalized sheet, whose entries are `l`-th roots of unity). So every state of the ambient at `A A`, read at the
classes of the replica tuples, is in the span of the mixed replicas of the field representatives of the native class
tables (`frameState_mem_span_replica`); and a flat matrix read at the replica tuples into that span lies in the span of
the mixed replica readings (`mem_span_mixedReads_of_posRead`; the zero table is a field representative). This gives
the native decoding of the ordinary branch (`ordNativeDec_frame`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.Decision.Replica
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open PlanarHom SymPlGH SymPlGH.GHStatement SymPlGH.FiniteType
open SymPlGH.Decision.Arithmetic (cycField mixedExp mixedExp_coprime mem_cycField torsionExp_pos)
open OrderedCoordinateMatrix

/-! ### Reads at the replica tuples -/

/-- **A flat matrix read at the replica tuples into the span of the mixed replicas of the field representatives of a
family of tables lies in the span of the mixed replica readings**: the reads at the replica tuples are arbitrary
(`exists_posRead_eq`), and a flat matrix with zero reads is a reading of the zero table. -/
theorem mem_span_mixedReads_of_posRead {N d k : ℕ} [NeZero k] (hd : 0 < d) {lam : Fin d → ℕ}
    {S : Set (Fin k × Fin k → ℂ)} {v : FM}
    (hv : posReadAt (posRep d k) v ∈ Submodule.span ℂ ((mixedReplica N lam ·) '' fieldReps N S)) :
    v ∈ Submodule.span ℂ (mixedReads N lam (posRep d k) S) := by
  set T := Submodule.span ℂ (mixedReads N lam (posRep d k) S)
  have key : ∀ f ∈ Submodule.span ℂ ((mixedReplica N lam ·) '' fieldReps N S),
      ∃ u ∈ T, posReadAt (posRep d k) u = f := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => ∃ u ∈ T, posReadAt (posRep d k) u = f) ?_
      ⟨0, T.zero_mem, map_zero _⟩ ?_ ?_ hf
    · rintro _ ⟨φ, hφ, rfl⟩
      have h1 := OddPal.exists_posRead_eq (d := d) (k := k) (mixedReplica N lam φ)
      obtain ⟨u, hu⟩ := h1
      exact ⟨u, Submodule.subset_span ⟨φ, hφ, 1, one_ne_zero, by rw [hu, one_smul]⟩, hu⟩
    · rintro f₁ f₂ - - ⟨u₁, h₁, e₁⟩ ⟨u₂, h₂, e₂⟩
      exact ⟨u₁ + u₂, T.add_mem h₁ h₂, by rw [map_add, e₁, e₂]⟩
    · rintro a f - ⟨u, h, e⟩
      exact ⟨a • u, T.smul_mem a h, by rw [map_smul, e]⟩
  have h2 := key _ hv
  obtain ⟨u, hu, e⟩ := h2
  have h0 : v - u ∈ T := Submodule.subset_span ⟨0, zero_mem_fieldReps S, 1, one_ne_zero, by
    rw [map_sub, e, sub_self, mixedReplica_zero hd, smul_zero]⟩
  have hv' : v = u + (v - u) := by abel
  rw [hv']
  exact T.add_mem hu h0

/-! ### States of the ambient of the frame at `A A` -/

section Frame

variable {q Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf}
  (Lr : OrdinaryLift fun x y => ι (Mq x y))

/-- **A placed state at `A A`, read at the classes of the replica tuples, is a multiple of the mixed replica of a field
representative of a native class table** (Lemma 41.2 and Section 17): the placement is a class pullback of a two-mark
value of the replica lift (`classLibrary`), whose class table is the mixed replica of a class table over `ℚ(ζ_l)` of a
two-mark tensor of the normalized sheet `σ M`, whose entries are `l`-th roots of unity. -/
theorem placedState_eq_replicaAt (P : Presentation q) (c : SheetCode) [NeZero (nCls c)] {σ : ℂ} (hσ : σ ≠ 0)
    (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin Q ≃ (Fin (ordDegAt pf c) → Fin q)) (J : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (Mq X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J (Lr.rowClass X) = π₀ ∘ e X)
    {ψ : Mat (fun _ : Unit => Lr.order) .empty (.tensor (.letter ()) (.letter ()))}
    (Pl : PlacedRectangular (classLibrary Lr) (RingHom.id ℂ) (rectOf Lr.order ψ)) :
    ∃ τ₀ ∈ fieldReps (ordLAt pf c) (ordNative P c), ∃ a : ℂ, ∀ W : Fin (ordDegAt pf c) → Fin (nCls c) × Fin (nCls c),
      ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) () = a * mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) τ₀ W := by
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  have hl1 : 1 < ordLAt pf c := by have := ordL_half_posAt pf c; have := ordL_eqAt pf c; omega
  obtain ⟨g, hg, cc, hcc, hgf⟩ := Pl.actual
  have hgf' : ∀ x : Fin 2 → Fin Q, g x = cc * ordinaryRectangularTensor Pl.table fun i => Lr.rowClass (x i) :=
    fun x => congrFun hgf x
  -- the normalized sheet over `ℚ(ζ_l)`
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix (Fin q) (Fin q) (cycField (ordLAt pf c)),
      ∀ x y, (M₀ x y : ℂ) = σ * P.field.complexEmbedding (P.interaction.table x y) :=
    ⟨fun x y => ⟨_, mem_cycField hl (hroot x y)⟩, fun _ _ => rfl⟩
  have hM₀1 : ∀ x y, M₀ x y ^ ordLAt pf c = 1 := fun x y => Subtype.ext (by
    rw [IntermediateField.coe_pow, hM₀, IntermediateField.coe_one]; exact hroot x y)
  have hMr' : ∀ X Y, (Mq.map ι) X Y =
      ∏ t, ((M₀ (e X t) (e Y t) ^ mixedExp (ordLAt pf c) t : cycField (ordLAt pf c)) : ℂ) := by
    intro X Y
    rw [Matrix.map_apply, hMr]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [IntermediateField.coe_pow, hM₀]
    rfl
  have h1 := replica_classTable hl (Nat.succ_pos _) e J (mixedExp_coprime hl1) M₀ hM₀1 (Mr := Mq.map ι) hMr' hπ₀s
    hπr hg hcc hgf'
  obtain ⟨g₀, hg₀, τ₀, hτ₀, hrep⟩ := h1
  have hmat : M₀.map (cycField (ordLAt pf c)).val.toRingHom =
      σ • (Matrix.of P.interaction.table).map P.field.complexEmbedding := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    exact hM₀ x y
  rw [hmat] at hg₀
  have hnat : (fun z => (τ₀ z : ℂ)) ∈ ordNative P c :=
    mem_ordNative_of_classTable P c hσ hπ₀ hg₀ fun x y => congrArg (fun z : cycField (ordLAt pf c) => (z : ℂ)) (hτ₀ x y)
  refine ⟨τ₀, mem_fieldReps_of_read hnat fun _ => rfl, Pl.scale⁻¹ * cc⁻¹, fun W => ?_⟩
  have hs : Pl.scale ≠ 0 := Pl.nonzero
  have ht : ∀ a b : Fin Lr.order, ordinaryRectangularTensor Pl.table ![a, b] = Pl.scale * ψ (a, b) () := by
    intro a b
    have h := congrFun (congrFun Pl.read ![a, b]) (fun i => Fin.elim0 i)
    simp only [Matrix.map_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul] at h
    have hl : ordinaryRectangularTensor Pl.table ![a, b] = Pl.table ![a, b] (fun i => Fin.elim0 i) := by
      simp only [ordinaryRectangularTensor]
      congr 1
      · funext j
        fin_cases j <;> rfl
      · funext i
        exact Fin.elim0 i
    rw [hl, h]
    simp only [rectOf, Matrix.submatrix_apply]
    congr 2
  have h : Pl.scale * ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) () =
      cc⁻¹ * mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) τ₀ W := by
    have h2 := hrep (fun t => (W t).1) (fun t => (W t).2)
    rw [ht] at h2
    exact h2
  rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- **Every state of the ambient of the frame at `A A`, read at the classes of the replica tuples, lies in the span
of the mixed replicas of the field representatives of the native class tables** (Section 43 and Lemma 41.2). -/
theorem frameState_mem_span_replicaAt (P : Presentation q) (c : SheetCode) [NeZero (nCls c)]
    (hdiag : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin Q ≃ (Fin (ordDegAt pf c) → Fin q)) (J : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (Mq X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J (Lr.rowClass X) = π₀ ∘ e X)
    {ψ : Mat (fun _ : Unit => Lr.order) .empty (.tensor (.letter ()) (.letter ()))}
    (hψ : ψ ∈ (frameAlph Lr hdiag frt r₀ c₀).homSpan .empty (.tensor (.letter ()) (.letter ()))) :
    (fun W : Fin (ordDegAt pf c) → Fin (nCls c) × Fin (nCls c) =>
        ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) ()) ∈
      Submodule.span ℂ ((mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) ·) '' fieldReps (ordLAt pf c) (ordNative P c)) := by
  refine Submodule.span_induction (p := fun ψ _ => (fun W : Fin (ordDegAt pf c) → Fin (nCls c) × Fin (nCls c) =>
      ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) ()) ∈
        Submodule.span ℂ ((mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) ·) '' fieldReps (ordLAt pf c) (ordNative P c)))
    ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨d, rfl⟩
    rcases frameAlph_placedOrZero Lr hdiag scale frt hr₀ hrh₀ hc₀ hW₀ d with h0 | hP
    · rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨Pl⟩ := hP
      have h1 := placedState_eq_replicaAt pf Lr P c hσ hroot e J hMr hπ₀ hπ₀s hπr Pl
      obtain ⟨τ₀, hτ₀, a, ha⟩ := h1
      have hf : (fun W : Fin (ordDegAt pf c) → Fin (nCls c) × Fin (nCls c) =>
          (frameAlph Lr hdiag frt r₀ c₀).read' d (J.symm fun t => (W t).1, J.symm fun t => (W t).2) ()) =
          a • mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) τ₀ := by
        funext W
        rw [ha W]
        rfl
      rw [hf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ₀, hτ₀, rfl⟩)
  · exact Submodule.zero_mem _
  · intro ψ₁ ψ₂ _ _ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro a ψ _ h
    exact Submodule.smul_mem _ a h

/-! ### The decoding at the leaves -/

section Corner

open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)
/-- **The decoding of the frame category at the leaves** (Section 43, the decoding identity of the frame category at
the tested word `A A`): for every leaf, a state `u` of the ambient of the frame on a word `T` (the class chart of the
leaf column), and, for every reading `M` of a map from the word of the leaf to the tested word, a map `C` of the
ambient from `T` to `A A` (the closure of the map) such that the decoded value `M_ℓ · M · M_{r_a}`, read at the
replica tuples of pairs of classes, is the state `C u` at the classes `J⁻¹` of the two tuples. -/
def OrdFrameDecode (hdiag : ∀ a, Lr.core a a = 1) (frt : OrdinaryFRT Mq) (r₀ : ℕ) (c₀ : ℂ) {d nC : ℕ} [NeZero nC]
    (J : Fin Lr.order ≃ (Fin d → Fin nC)) (s : Shape) (A : ℕ → FM) (lay : RowsLayout) : Prop :=
  ∀ y ∈ lay.2.1, ∃ (T : Word Unit) (u : Mat (frameAlph Lr hdiag frt r₀ c₀).dim .empty T),
    u ∈ (frameAlph Lr hdiag frt r₀ c₀).homSpan .empty T ∧
    ∀ M, CornerRd G R D hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1)) M →
      ∃ Cm ∈ (frameAlph Lr hdiag frt r₀ c₀).homSpan T (.tensor (.letter ()) (.letter ())),
        ∀ W : Fin d → Fin nC × Fin nC, posReadAt (posRep d nC) (leafDec s A lay y M) W =
          (Cm * u) (J.symm fun t => (W t).1, J.symm fun t => (W t).2) ()

/-- **The native decoding of the ordinary branch at the frame** (Section 43 and Lemma 41.2): with the decoding of
the frame category of the replica lift at the leaves (`OrdFrameDecode`), the decoded value of every map at the tested
word lies in the span of the mixed replica readings of the field representatives of the native class tables. -/
theorem ordNativeDec_frameAt (P : Presentation q) (c : SheetCode) [NeZero (nCls c)]
    (hdiag : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin Q ≃ (Fin (ordDegAt pf c) → Fin q)) (J : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (Mq X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J (Lr.rowClass X) = π₀ ∘ e X) {s : Shape} {A : ℕ → FM} {lay : RowsLayout}
    (H : OrdFrameDecode Lr G R D hz hdiag frt r₀ c₀ J s A lay) :
    OrdNativeDecAt pf G R D hz P c s A lay := by
  intro y hy M hM
  obtain ⟨T, u, hu, hdec⟩ := H y hy
  obtain ⟨Cm, hCm, hv⟩ := hdec M hM
  refine mem_span_mixedReads_of_posRead (d := ordDegAt pf c) (Nat.succ_pos _) ?_
  have hfun : posReadAt (posRep (ordDegAt pf c) (nCls c)) (leafDec s A lay y M) =
      fun W => (Cm * u) (J.symm fun t => (W t).1, J.symm fun t => (W t).2) () := funext hv
  rw [hfun]
  exact frameState_mem_span_replicaAt pf Lr P c hdiag scale frt hr₀ hrh₀ hc₀ hW₀ hσ hroot e J hMr hπ₀ hπ₀s hπr
    ((frameAlph Lr hdiag frt r₀ c₀).comp_mem hu hCm)

end Corner

end Frame

end SymPlGH.Decision.Compile.Bal.OrdPal
