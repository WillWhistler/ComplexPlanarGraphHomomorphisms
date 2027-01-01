module

public import SymPlGH.Even.Direct.Route.RouteTypedCopy
public import SymPlGH.Even.Direct.Even.EvenIslandCharts
public import SymPlGH.Even.Direct.FoldedExtractionOfTransport
public import SymPlGH.Even.Support.GateDual
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# The closures of the charts and the dual rails of the route are natural at the datum of the typed names

Lemma 14.37 (the closure is one more bounded local map before the row is read on the input lines), Section 14,
Lemma 14.24 (the passage of a code through a current is the restriction of the cable of its passage through the
strand; the passages of the rails at the lifts).

A unitary passage `σ` of a code through a strand has the cable `Φ_(j i)(X) = Σ_l B_(l i) X B_(l j)` on the matrices of
the strand, `B_(l i)(u, u') = σ(u, l; i, u')`. When its compression `h_(j i)(a', a) = ⟨M_(a'), Φ_(j i)(M_a)⟩` to an
orthonormal family `M` is unitary, the cable keeps the span of the family:
`Φ_(j i)(M_a) = Σ_(a') h_(j i)(a', a) M_(a')` (`cable_keeps_of_unitary`, from the slide of a compression,
`restrictProbePassage_block_slide_of_isometry`). With the reflection and the hermitian blocks of `σ` and the
self-adjoint blocks of `h`, the closure of the chart of the current, `[Nᵛ] → [Aᵛ, A]` with the entries
`conj M_t(x, z)`, then intertwines the passages of the code through its two words (`closure_square`). The passages of
the local codes through the strands and through the bank currents have these data
(`EvenTableLetters.localPassage_current_keeps`).

The passage of the dual rail of a shore through an old letter has the gate data of the table at every right lift
(`EvenTableLetters.routeRail_swapGateData`); off the old letters the strand blocks of the table vanish
(`EvenTableLetters.pass_of_not_old`), and a coupon with zero entries is natural (`EvenDatumCore.codeNatural_of_zero`).
So the passage of the dual rail through every letter, read by the strips and the leaves of the island cores, is natural
at the typed datum (`routeTD_rot_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

/-! ## The cable of a unitary passage keeps the span of a compressed family -/

section Cable

/-- **The cable of a unitary passage keeps the span of an orthonormal family on which its compression is unitary**
(Section 14 and Lemma 14.24): for a unitary passage `σ` of `p` code colours through a strand of `q` colours, an
orthonormal
family `M` of `d` matrices of the strand and the compression `h_(j i)(a', a) = ⟨M_(a'), Φ_(j i)(M_a)⟩` of the cable
`Φ_(j i)(X) = Σ_l B_(l i) X B_(l j)`, if `h` has self-adjoint blocks and resolves the identity, then
`Φ_(j i)(M_a) = Σ_(a') h_(j i)(a', a) M_(a')`. -/
theorem cable_keeps_of_unitary {q p d : ℕ} (σ : ℕ → ℕ → ℕ → ℕ → ℂ) (hσ : UnitaryPassage q p σ)
    (M : ℕ → ℕ → ℕ → ℂ)
    (orth : ∀ a' a : Fin d, ∑ u : Fin q, ∑ v : Fin q, star (M a' u v) * M a u v = if a' = a then 1 else 0)
    (h : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hh : ∀ (j i : Fin p) (a' a : Fin d), h j i a' a = ∑ u : Fin q, ∑ v : Fin q, star (M a' u v) *
      ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ u l i u' * M a u' v' * σ v' l j v)
    (hSA : ∀ (j i : Fin p) (a' a : Fin d), star (h j i a' a) = h j i a a')
    (hU : ∀ (f f' : Fin p) (i j : Fin d), ∑ k : Fin p, ∑ m : Fin d, h k f i m * h k f' m j =
      if f = f' ∧ i = j then 1 else 0)
    (j i : Fin p) (a : Fin d) (u v : Fin q) :
    ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ u l i u' * M a u' v' * σ v' l j v =
      ∑ a' : Fin d, h j i a' a * M a' u v := by
  set σF : Matrix (Fin q × Fin p) (Fin p × Fin q) ℂ := Matrix.of fun x y => σ x.1 x.2 y.1 y.2 with hσF
  have σIso : σFᴴ * σF = 1 := by
    ext ⟨v₀, k⟩ ⟨v₁, k'⟩
    simp only [hσF, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    exact hσ.iso v₀ k v₁ k'
  have σCoiso : σF * σFᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm (Fin p) (Fin q))).mp σIso
  set JM : Matrix (Fin q × Fin q) (Fin d) ℂ := Matrix.of fun x a => M a x.1 x.2 with hJM
  have jIso : JMᴴ * JM = 1 := by
    ext a' a₀
    simp only [hJM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    exact orth a' a₀
  have block : ∀ (j₀ i₀ : Fin p) (a' a₀ : Fin d),
      passageBlock (restrictProbePassage JM (mixedProbePassage σF σF)) j₀ i₀ a' a₀ = h j₀ i₀ a' a₀ := by
    intro j₀ i₀ a' a₀
    have e := restrictedMixed_conj_apply (1 : Matrix (Fin d) (Fin d) ℂ) JM JM
      (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) σF j₀ i₀ a' a₀
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at e
    rw [e, hh]
    rfl
  have compressed : (restrictProbePassage JM (mixedProbePassage σF σF))ᴴ *
      restrictProbePassage JM (mixedProbePassage σF σF) = 1 := by
    ext ⟨f, i'⟩ ⟨f', j'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    have e : ∀ (m : Fin d) (k : Fin p),
        star (restrictProbePassage JM (mixedProbePassage σF σF) (m, k) (f, i')) *
          restrictProbePassage JM (mixedProbePassage σF σF) (m, k) (f', j') = h k f i' m * h k f' m j' := by
      intro m k
      rw [show restrictProbePassage JM (mixedProbePassage σF σF) (m, k) (f, i') =
          passageBlock (restrictProbePassage JM (mixedProbePassage σF σF)) k f m i' from rfl,
        show restrictProbePassage JM (mixedProbePassage σF σF) (m, k) (f', j') =
          passageBlock (restrictProbePassage JM (mixedProbePassage σF σF)) k f' m j' from rfl,
        block, block, hSA]
    simp only [e]
    rw [Finset.sum_comm]
    exact hU f f' i' j'
  have rU := mixedProbePassage_unitary σF σF σIso σCoiso σIso σCoiso
  have slide := restrictProbePassage_block_slide_of_isometry JM jIso (mixedProbePassage σF σF) rU.1 compressed j i
  have e := congrFun (congrFun slide (u, v)) a
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [block] at e
  simp only [Fintype.sum_prod_type, passageBlock, mixedProbePassage_apply, hJM, hσF, Matrix.of_apply] at e
  have lhs : ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ u l i u' * M a u' v' * σ v' l j v =
      ∑ u' : Fin q, ∑ v' : Fin q, (∑ k : Fin p, σ u k i u' * σ v' k j v) * M a u' v' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [lhs, e]
  exact Finset.sum_congr rfl fun a' _ => mul_comm _ _

/-- **The closure of the chart of a kept family intertwines the passages of the code** (Section 14
and Lemma 14.37): for a
passage `σ` with reflected ports and hermitian blocks whose cable keeps the span of `M` with the self-adjoint
compression `h`, the closure `[Nᵛ] → [Aᵛ, A]` with entries `conj M_t(x, z)` carries the passage of the code through
the two rails, code `l` in and `l'` out, to the passage through the dual letter of the family, read by the mate of
`h`. -/
theorem closure_square {q p d : ℕ} (σ : ℕ → ℕ → ℕ → ℕ → ℂ) (M : ℕ → ℕ → ℕ → ℂ) (h : ℕ → ℕ → ℕ → ℕ → ℂ)
    (refl : ∀ (f x : Fin q) (l y : Fin p), σ f l y x = σ x y l f)
    (herm : ∀ (f x : Fin q) (l y : Fin p), star (σ f l y x) = σ x l y f)
    (hSA : ∀ (j i : Fin p) (a' a : Fin d), star (h j i a' a) = h j i a a')
    (keeps : ∀ (j i : Fin p) (a : Fin d) (u v : Fin q),
      ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ u l i u' * M a u' v' * σ v' l j v =
        ∑ a' : Fin d, h j i a' a * M a' u v)
    (l' l : Fin p) (z x : Fin q) (tt : Fin d) :
    ∑ k : Fin p, ∑ w₁ : Fin q, ∑ w₂ : Fin q, σ z k l w₁ * σ x l' k w₂ * star (M tt w₂ w₁) =
      ∑ w : Fin d, star (M w x z) * h l l' tt w := by
  have r : ∑ w : Fin d, star (M w x z) * h l l' tt w =
      star (∑ m : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ x m l' u' * M tt u' v' * σ v' m l z) := by
    rw [keeps l l' tt x z, star_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul', hSA l l' w tt, mul_comm]
  rw [r, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [star_mul', star_mul', herm x w₂ k l', herm w₁ z k l, refl w₂ x k l']
  ring

/-- **The closure square with a scale**: the closure square for the closure with entries `κ conj M_t(x, z)`. -/
theorem closure_square_smul {q p d : ℕ} (σ : ℕ → ℕ → ℕ → ℕ → ℂ) (M : ℕ → ℕ → ℕ → ℂ) (h : ℕ → ℕ → ℕ → ℕ → ℂ)
    (refl : ∀ (f x : Fin q) (l y : Fin p), σ f l y x = σ x y l f)
    (herm : ∀ (f x : Fin q) (l y : Fin p), star (σ f l y x) = σ x l y f)
    (hSA : ∀ (j i : Fin p) (a' a : Fin d), star (h j i a' a) = h j i a a')
    (keeps : ∀ (j i : Fin p) (a : Fin d) (u v : Fin q),
      ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, σ u l i u' * M a u' v' * σ v' l j v =
        ∑ a' : Fin d, h j i a' a * M a' u v)
    (κ : ℂ) (l' l : Fin p) (z x : Fin q) (tt : Fin d) :
    ∑ k : Fin p, ∑ w₁ : Fin q, ∑ w₂ : Fin q, σ z k l w₁ * σ x l' k w₂ * (κ * star (M tt w₂ w₁)) =
      ∑ w : Fin d, κ * star (M w x z) * h l l' tt w := by
  have e := closure_square σ M h refl herm hSA keeps l' l z x tt
  calc _ = κ * ∑ k : Fin p, ∑ w₁ : Fin q, ∑ w₂ : Fin q, σ z k l w₁ * σ x l' k w₂ * star (M tt w₂ w₁) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = κ * ∑ w : Fin d, star (M w x z) * h l l' tt w := by rw [e]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Cable

/-! ## The passages of the local codes keep the bank currents -/

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The strand blocks vanish off the old letters** (Theorem 14.1): a letter numbering no key has no blocks. -/
theorem pass_of_not_old (s : Bool) (x : Letter) (hx : x.1 ∉ E.oldLetters) (j i a' a : ℕ) :
    E.pass s x j i a' a = 0 := by
  have h : ¬ ∃ k, tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) k = x.1 :=
    fun h => hx ((E.mem_oldLetters x.1).mpr h)
  change codeBlocks (tableLetterIndex D DL DR) (fun k => (E.letter k).pass s) x j i a' a = 0
  simp only [codeBlocks]
  rw [dite_eq_right h]

/-- The coordinates of a bank current in the strand coordinates are its matrix coordinates. -/
theorem strandCoord_bank_coord (s : Bool) (M : TableBank DL DR s) (a : ℕ) (u v : Fin q) :
    E.strandCoord s (E.bankN s M) a u v = E.bankCoord s M a u v := by
  rw [E.strandCoord_bank_fin]
  cases s <;> rfl

/-- **The passages of the local codes through a bank current are magic** (Lemma 14.24), read in `ℂ`. -/
theorem localCodePass_magic (c : VariantCode D DL DR C) :
    MagicBlocks E.dim E.oldLetters (E.Ts.size (LocalCode.forget c))
      (mapBlocks E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c)) := by
  cases c with
  | inl r => exact (E.variantPass_magic (keyVariantReads D DL DR C fixed finite) r).map E.K.complexEmbedding E.star_emb
  | inr b =>
    cases b
    · exact (E.codeMagic 1).map E.K.complexEmbedding E.star_emb
    · exact (E.codeMagic 0).map E.K.complexEmbedding E.star_emb

include fixed finite in
/-- **The passage of a local code through a bank current is the compression of the cable of its passage through the
strand** (Lemma 14.24): the restriction to the matrix coordinates of the current. -/
theorem localCodePass_current (s : Bool) (c : VariantCode D DL DR C) (M : TableBank DL DR s)
    (j i a' a : ℕ) :
    E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c (E.bankN s M, false) j i a' a) =
      ∑ u : Fin q, ∑ v : Fin q, star (E.K.complexEmbedding (E.strandCoord s (E.bankN s M) a' u v)) *
        ∑ l : Fin (E.Ts.size (LocalCode.forget c)), ∑ u' : Fin q, ∑ v' : Fin q,
          E.localPassage s c u l i u' * E.K.complexEmbedding (E.strandCoord s (E.bankN s M) a u' v') *
            E.localPassage s c v' l j v := by
  have hM : E.bankN s M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s :=
    ⟨M, rfl⟩
  cases c with
  | inl r => exact E.variantPass_current fixed finite s r _ hM j i a' a
  | inr b =>
    cases b
    · change E.K.complexEmbedding (E.codePass 1 (E.bankN s M, false) j i a' a) = _
      rw [← E.codeAtSource_one 1 _ j i a' a, E.codeAtSource_of_mem 1 1 s _ hM]
      rfl
    · change E.K.complexEmbedding (E.codePass 0 (E.bankN s M, false) j i a' a) = _
      rw [← E.codeAtSource_one 0 _ j i a' a, E.codeAtSource_of_mem 0 1 s _ hM]
      rfl

include fixed finite in
/-- **The cable of the passage of a local code through a strand keeps the bank currents of the strand** (Section 14 and
Lemma 14.24): `Φ_(j i)(M_a) = Σ_(a') h_(j i)(a', a) M_(a')`, `h` the passage of the code through the current. -/
theorem localPassage_current_keeps (s : Bool) (c : VariantCode D DL DR C) (M : TableBank DL DR s) {p : ℕ}
    (hp : p = E.Ts.size (LocalCode.forget c)) (j i : Fin p) (a : Fin (E.dim (E.bankN s M))) (u v : Fin q) :
    ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q,
        E.localPassage s c u l i u' * E.K.complexEmbedding (E.strandCoord s (E.bankN s M) a u' v') *
          E.localPassage s c v' l j v =
      ∑ a' : Fin (E.dim (E.bankN s M)),
        E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c (E.bankN s M, false) j i a'
          a) * E.K.complexEmbedding (E.strandCoord s (E.bankN s M) a' u v) := by
  subst hp
  have hold : (E.bankN s M, false).1 ∈ E.oldLetters := E.bankKey_mem s M
  have hM := E.localCodePass_magic fixed finite c
  refine cable_keeps_of_unitary (E.localPassage s c) (E.localPassage_unitary s c)
    (fun a u v => E.K.complexEmbedding (E.strandCoord s (E.bankN s M) a u v)) ?_
    (fun j i a' a => E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c
      (E.bankN s M, false) j i a' a))
    (fun j i a' a => E.localCodePass_current fixed finite s c M j i a' a)
    (fun j i a' a => hM.selfAdjoint (E.bankN s M, false) hold j i a' a)
    (fun f f' i j => (SymPlGH.Even.Support.blockUnitary_of_magic hM (E.bankN s M, false) hold).left f f' i j)
    j i a u v
  intro a' a₀
  have e := congrArg E.K.complexEmbedding (E.bankCoord_orthonormal s M a' a₀ a'.isLt a₀.isLt)
  simp only [map_sum, map_mul, E.star_emb] at e
  simp only [E.strandCoord_bank_coord s M]
  rw [e]
  by_cases h : a' = a₀
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h), map_one]
  · rw [ite_eq_right h, ite_eq_right (fun e' => h (Fin.ext e')), map_zero]

include fixed finite in
/-- **The dual orientation of an old letter carries the mates of the blocks of every local code** (Theorem 14.1). -/
theorem localCodePass_dual (c : VariantCode D DL DR C) {n : ℕ} (hn : n ∈ E.oldLetters) (j i a b : ℕ) :
    E.localCodePass (keyVariantReads D DL DR C fixed finite) c (n, true) j i a b =
      E.localCodePass (keyVariantReads D DL DR C fixed finite) c (n, false) i j b a := by
  cases c with
  | inl r =>
    exact E.variantPass_mate_self fixed finite (keyVariantReads_shared D DL DR C fixed finite) (n, false) hn r j i a b
  | inr b' =>
    cases b'
    · exact E.codeMate 1 (n, false) hn j i a b
    · exact E.codeMate 0 (n, false) hn j i a b

end EvenTableLetters

end Table

/-! ## The closures and the zero coupons of a datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of a closure at a code of the datum** (Lemma 14.37): numbered atoms of the code; the blocks `hc`,
`ha`, `hb` by which the datum passes the input letter `c` and the two output letters `a`, `b`; the entries `γ` of the
table `G` of the coupon `[c] → [a, b]`; and the square of the passages of the code through `[a, b]` and through `[c]`
with `γ`. -/
def CloseGateData (t : C.sorts) (c a b : Letter) (G : List ℕ → List ℕ → K') : Prop :=
  ∃ (p dc da db : ℕ) (atom : C.family.X t ≃ Fin p) (hc ha hb : ℕ → ℕ → ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℕ → ℂ),
    C.dim (C.lo c) = dc ∧ C.dim (C.lo a) = da ∧ C.dim (C.lo b) = db ∧
    (∀ l k (y z : Fin (C.dim (C.lo c))), passageBlock ((C.letterCarrier (C.lo c)).pass t) l k y z =
      hc (atom l) (atom k) y z) ∧
    (∀ l k (y z : Fin (C.dim (C.lo a))), passageBlock ((C.letterCarrier (C.lo a)).pass t) l k y z =
      ha (atom l) (atom k) y z) ∧
    (∀ l k (y z : Fin (C.dim (C.lo b))), passageBlock ((C.letterCarrier (C.lo b)).pass t) l k y z =
      hb (atom l) (atom k) y z) ∧
    (∀ y₁ y₂ z, y₁ < da → y₂ < db → z < dc → e (G [y₁, y₂] [z]) = γ y₁ y₂ z) ∧
    ∀ i j, i < p → j < p → ∀ y₁ y₂ z, y₁ < da → y₂ < db → z < dc →
      ∑ k : Fin p, ∑ w₁ : Fin da, ∑ w₂ : Fin db, ha k j y₁ w₁ * hb i k y₂ w₂ * γ w₁ w₂ z =
        ∑ w : Fin dc, γ y₁ y₂ w * hc i j w z

variable {C}

/-- **A closure with gate data intertwines the passages of the code through its two words** (Lemma 14.37). -/
theorem wordIntertwines_close {t : C.sorts} {c a b : Letter} {G : List ℕ → List ℕ → K'}
    (data : C.CloseGateData t c a b G) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [C.lo c])
      (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a, C.lo b])
      (fun o i => e (G (idxList C.dim [C.lo a, C.lo b] o) (idxList C.dim [C.lo c] i))) := by
  obtain ⟨p, dc, da, db, atom, hc, ha, hb, γ, edc, eda, edb, ic, ia, ib, hG, sq⟩ := data
  subst edc eda edb
  intro l' l
  rw [passageBlock_wordC_pair, passageBlock_wordC_single]
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨z, ⟨⟩⟩
  have eL : ∀ (x₁ : Fin (C.dim (C.lo a))) (x₂ : Fin (C.dim (C.lo b))), e (G [x₁, x₂] [z]) = γ x₁ x₂ z :=
    fun x₁ x₂ => hG _ _ _ x₁.isLt x₂.isLt z.isLt
  have eR : ∀ w : Fin (C.dim (C.lo c)), e (G [y₁, y₂] [w]) = γ y₁ y₂ w :=
    fun w => hG _ _ _ y₁.isLt y₂.isLt w.isLt
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one, idxList, ia, ib, ic, eL, eR]
  rw [← sq _ _ (atom l').isLt (atom l).isLt _ _ _ y₁.isLt y₂.isLt z.isLt]
  have reorder : ∀ (F : C.family.X t → Fin (C.dim (C.lo a)) → Fin (C.dim (C.lo b)) → ℂ),
      ∑ x₁, ∑ x₂, ∑ u, F u x₁ x₂ = ∑ u, ∑ x₁, ∑ x₂, F u x₁ x₂ := fun F =>
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  simp only [Finset.sum_mul]
  rw [reorder]
  exact Fintype.sum_equiv atom _ _ fun u => rfl

/-- **A closure with gate data at every code is natural for every code** (Lemmas 14.24 and 14.37). -/
theorem codeNatural_close (k : Fin C.coupons) {c a b : Letter} (hw : C.couponWords k = ([c], [a, b]))
    (data : ∀ t, C.CloseGateData t c a b (C.couponTable k)) : C.CodeNatural k := by
  intro t
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  rw [hw]
  exact wordIntertwines_close (data t)

variable (C) in
/-- **A coupon with zero entries is natural for every code.** -/
theorem codeNatural_of_zero (k : Fin C.coupons) (h0 : ∀ o i, C.couponTable k o i = 0) : C.CodeNatural k := by
  intro t l' l
  have hz : C.couponMatrixC k = 0 := by
    ext o i
    simp only [EvenDatumCore.couponMatrixC, h0, map_zero, Matrix.zero_apply]
  rw [hz, Matrix.mul_zero, Matrix.zero_mul]

end EvenDatumCore

/-! ## The closures and the zero rail passages at the datum of the typed names -/

section RouteClose

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} {l N A : ℕ}

/-- **The typed words of a closure** (Lemma 14.24): at the right lift `ρ` the closure `[Nᵛ] → [Aᵛ, A]` of a
current and a rail of permutation one is typed at `ρ`. -/
theorem typedClose_words (hTC : TypedCouponsOf TD s C)
    (h : CouponKey.occ l [(N, true)] [(A, true), (A, false)] ∈ κ.keys (T := T)) (hN : N ∈ κ.names)
    (hA : A ∈ κ.names) (hsN : s (N, true) = 1) (hsA : s (A, true) = 1) (hsA' : s (A, false) = 1)
    (ρ : Equiv.Perm V) :
    TD.couponWords (hTC.num (.inl (H.idx _ h, ρ))) =
      ([typedLetter s (N, true) ρ], [typedLetter s (A, true) ρ, typedLetter s (A, false) ρ]) := by
  have hcN : canonLetter κ.names (N, true) = (N, true) := Prod.ext (canonName_of_mem hN) rfl
  have hcA : canonLetter κ.names (A, true) = (A, true) := Prod.ext (canonName_of_mem hA) rfl
  have hcA' : canonLetter κ.names (A, false) = (A, false) := Prod.ext (canonName_of_mem hA) rfl
  rw [(hTC.num_spec _).1]
  simp only [typedCouponWords, H.idx_words, RouteKeyData.words, List.map_cons, List.map_nil, hcN, hcA, hcA',
    LiftedCodes.walk, hsN, hsA, hsA', one_mul, inv_one, typedWord]

/-- **A closure is natural for every code of the typed datum at a right lift** (Lemmas 14.24 and 14.37), given its gate
data at every code. -/
theorem codeNatural_routeClose (hTC : TypedCouponsOf TD s C)
    (h : CouponKey.occ l [(N, true)] [(A, true), (A, false)] ∈ κ.keys (T := T)) (hN : N ∈ κ.names)
    (hA : A ∈ κ.names) (hsN : s (N, true) = 1) (hsA : s (A, true) = 1) (hsA' : s (A, false) = 1)
    (ρ : Equiv.Perm V)
    (data : ∀ t, TD.CloseGateData t (typedLetter s (N, true) ρ) (typedLetter s (A, true) ρ)
      (typedLetter s (A, false) ρ) (C.couponTable (H.idx _ h))) :
    TD.CodeNatural (hTC.num (.inl (H.idx _ h, ρ))) :=
  TD.codeNatural_close _ (typedClose_words H hTC h hN hA hsN hsA hsA' ρ) fun t => by
    rw [(hTC.num_spec _).2]
    exact data t

/-- **A closure is natural at the typed datum** (Lemmas 14.24 and 14.37: the closure of a chart of a
current has difference one): at every lift, given the gate data of the typed closure at every right lift and every
code. -/
theorem routeClose_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (h : CouponKey.occ l [(N, true)] [(A, true), (A, false)] ∈ κ.keys (T := T)) (hN : N ∈ κ.names)
    (hA : A ∈ κ.names) (hsN : s (N, true) = 1) (hsA : s (A, true) = 1) (hsA' : s (A, false) = 1)
    (data : ∀ ρ t, TD.CloseGateData t (typedLetter s (N, true) ρ) (typedLetter s (A, true) ρ)
      (typedLetter s (A, false) ρ) (C.couponTable (H.idx _ h))) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.idx _ h)) := by
  have hσ : ∀ y : Letter, y.1 ∈ κ.names → (routeLifted TD f conj s).σ (C.lo y) = s y := fun y hy => by
    change s (untypedLetter (C.lo y)) = s y
    rw [untypedLetter_lo_canon C y, show canonLetter κ.names y = y from Prod.ext (canonName_of_mem hy) rfl]
  have hk : wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.input (C.tableCoupon f conj (H.idx _ h))) =
      wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.output (C.tableCoupon f conj (H.idx _ h))) := by
    rw [H.idx_input, H.idx_output]
    simp only [RouteKeyData.words, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil,
      hσ (N, true) hN, hσ (A, true) hA, hσ (A, false) hA, hsN, hsA, hsA', one_mul]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws (routeTypedCoupon hTC ρ (C.tableCoupon f conj (H.idx _ h)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _
    (codeNatural_routeClose H hTC h hN hA hsN hsA hsA' ρ (data ρ))

/-- **A passage of a rail with zero entries is natural at the typed datum** at every lift: the rail of permutation one
leaves the permutations of the two words equal, and the zero map intertwines every passage. -/
theorem routeRailZero_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) {a : Letter} {rotIdx : Letter → Fin C.coupons}
    (ha : a.1 ∈ κ.names) (hrail : s a = 1) (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter)
    (h0 : ∀ o i, C.couponTable (rotIdx z) o i = 0) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx z)) := by
  have hσ : (routeLifted TD f conj s).σ (C.lo a) = 1 := by
    change s (untypedLetter (C.lo a)) = 1
    rw [untypedLetter_lo_canon C a, show canonLetter κ.names a = a from Prod.ext (canonName_of_mem ha) rfl]
    exact hrail
  have hk : wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.input (C.tableCoupon f conj (rotIdx z))) =
      wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.output (C.tableCoupon f conj (rotIdx z))) := by
    rw [C.tableCoupon_input, C.tableCoupon_output, rotIn, rotOut]
    simp only [wordPerm_cons, wordPerm_nil, hσ, one_mul, mul_one]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws (routeTypedCoupon hTC ρ (C.tableCoupon f conj (rotIdx z)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _ (TD.codeNatural_of_zero _ fun o i => by
    rw [(hTC.num_spec _).2]
    exact h0 o i)

end RouteClose

/-! ## The closures and the dual rails of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The labels of the closures of the route tell their strands and charts apart**: the closure label of the chart
`ch` on the strand of the shore `s` is `8 + 2 ch + [s]` above the host passage label. -/
theorem routeIslandClose_inj {s s' : Bool} {ch ch' : ℕ}
    (h : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s') 0 ch') =
      (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) :
    s' = s ∧ ch' = ch := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  change (routeTableInputs X).islandLabelAt (8 + 2 * ch' + (routeTableInputs X).shoreBit
      ((routeTable X R).L.strand s')) =
    (routeTableInputs X).islandLabelAt (8 + 2 * ch + (routeTableInputs X).shoreBit ((routeTable X R).L.strand s)) at h
  rw [fit.strand, fit.strand, (routeTableInputs X).shoreBit_strandLetter,
    (routeTableInputs X).shoreBit_strandLetter] at h
  unfold EvenTableInputs.islandLabelAt at h
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
  · exact ⟨rfl, by omega⟩
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · exact ⟨rfl, by omega⟩

/-- **A closure key of the route is the closure of the chart of a current of the bank of its shore** (Lemma 14.37): a
key at the closure label of the chart `ch` on the strand of the shore `s` with the two rails of that strand as output
is the closure `[Mᵛ] → [Aᵛ, A]` of a current `M` of the bank, and `ch` is the unnormalised chart of `M`. -/
theorem routeClosure_key {s : Bool} {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R))
    (hv : v = [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) :
    ∃ M : TableBank DL DR s, u = [((routeLetters X).bankN s M, true)] ∧
      ch = EvenTableInputs.labelNumber
        (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  obtain ⟨-, ht⟩ := (mem_keys_occ (routeKeyData X R)).mp h
  have hapart := (routeTable X R).islandApart ((routeTable X R).L.strand s) ch
    ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) (by simp [ReplayTable.islandLabel])
  have hold : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) ∉ (routeTable X R).oldLabels :=
    hapart.1
  have hnd : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) ∉
      decoderLabels (routeTable X R) := by
    intro hm
    rcases List.mem_append.mp hm with h' | h'
    · exact (hapart.2.2.2.2.2.2 false).2.1 h'
    · exact (hapart.2.2.2.2.2.2 true).2.1 h'
  unfold routeTypes at ht
  rw [ite_eq_right hold] at ht
  have ht' : (u, v) ∈ closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R)
      ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) :=
    (List.mem_append.mp ht).resolve_left (by
      rw [RouteKeyData.extraTypes_withDecoders_of_not_mem _ hnd]
      exact List.not_mem_nil)
  unfold closureTypes at ht'
  obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp ht'
  obtain ⟨ch', hch', hc'⟩ := List.mem_flatMap.mp hs'
  by_cases hl : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s') 0 ch') =
      (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)
  · rw [ite_eq_left hl] at hc'
    obtain ⟨rfl, rfl⟩ := routeIslandClose_inj X R hl
    obtain ⟨tp, htp, hcl⟩ := List.mem_filterMap.mp hc'
    unfold routeChartTypes at htp
    obtain ⟨s'', -, hs''⟩ := List.mem_flatMap.mp htp
    obtain ⟨ω, hω, hωt⟩ := List.mem_filterMap.mp hs''
    by_cases hω' : EvenTableInputs.atVacuum (St := NormalState D period) (Cat := SeedCat D period) s''
        (fun M => EvenTableInputs.labelNumber
          (.chartRaw s'' M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) 0 ω = ch'
    · rw [ite_eq_left hω'] at hωt
      cases hωt
      obtain ⟨M, rfl⟩ := EvenTableInputs.mem_vacua fit s'' _ hω
      rw [closureType_chart] at hcl
      obtain ⟨hu, hv'⟩ := Prod.mk.inj (Option.some.inj hcl)
      have hss : (routeTable X R).L.strand s'' = (routeTable X R).L.strand s' := by
        have e := hv'.trans hv
        exact (Prod.mk.inj (List.cons.inj e).1).1
      have hs : s'' = s' := by
        cases s'' <;> cases s'
        · rfl
        · exact absurd hss (routeStrands_ne X R)
        · exact absurd hss.symm (routeStrands_ne X R)
        · rfl
      subst hs
      refine ⟨M, ?_, ?_⟩
      · rw [← hu, (routeTableInputs X).foldVacLetter_vacuum]
      · rw [← hω', EvenTableInputs.atVacuum_number]
    · rw [ite_eq_right hω'] at hωt
      cases hωt
  · rw [ite_eq_right hl] at hc'
    exact absurd hc' List.not_mem_nil

/-- **The entries of the closure of the chart of a current** (Lemmas 14.22 and 14.37): the unnormalised chart bent to
the dual letter, `(vacUnit)⁻¹ conj M_t(x, z)` at the rails `[z, x]` and the dual current at `t`. -/
theorem routeClosure_entry (s : Bool) (M : TableBank DL DR s) (tt z x : ℕ) (hz : z < q) (hx : x < q) :
    (routeTable X R).alphabet.coupon ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)] [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]
      [z, x] [tt] =
    (((routeLetters X).vacUnit s M)⁻¹ : (routeLetters X).K.Kˣ) *
      star ((routeLetters X).bankCoord s M tt ⟨x, hx⟩ ⟨z, hz⟩) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  have hch : EvenTableInputs.labelNumber
      (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) ∈
        (routeTable X R).charts s := by
    rw [fit.charts s]
    exact EvenTableInputs.chartRaw_mem_chartList s M
  refine ((routeTable X R).enlargedClosureLaw s ((routeLetters X).bankN s M) _ hch tt z x).trans ?_
  obtain ⟨-, hc, hp, hq, hs, -⟩ := (routeTable X R).chartsApart s _ hch
  rw [(routeTable X R).alphabet_coupon_physical (hs false).1 (hs true).1]
  simp only [physicalAlphabet, hc, hp, hq, ↓reduceIte]
  rw [fit.coupon, fit.strand s]
  change (routeTableInputs X).tableCoupon _ [] ((routeLetters X).chartWordOf s M) [tt, z, x] [] = _
  rw [(routeTableInputs X).tableCoupon_chartRaw s M tt z x]
  congr 1
  exact (routeTableInputs X).tableCoupon_chart s M tt ⟨x, hx⟩ ⟨z, hz⟩

/-- **The typed closure of the chart of a current has its gate data at every code** (Section 14 and
Lemmas 14.24 and 14.37):
the dual current at the right lift `ρ` reads the mates of the passage of the local code `ρ t` through the current, the
two rails read the passage of that code through their strand, and the square is the closure square of the cable of
that passage, which keeps the current (`localPassage_current_keeps`). -/
theorem routeTD_closeGateData (s : Bool) (M : TableBank DL DR s) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (t : VariantCode D DL DR C) (G : List ℕ → List ℕ → (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeLetters X).K.complexEmbedding (G [y₁, y₂] [z]) =
        (routeLetters X).K.complexEmbedding ((((routeLetters X).vacUnit s M)⁻¹ : (routeLetters X).K.Kˣ) *
          star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩))) :
    (routeTD X R).CloseGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeLetters X).bankN s M, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand s, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand s, false) ρ) G := by
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hNn : (routeLetters X).bankN s M ∈ (routeKeyData X R).names := routeNames_old X R _ hNo
  have hpp : (routeLetters X).Ts.size (LocalCode.forget t) =
      (routeLetters X).Ts.size (LocalCode.forget (LocalCode.relabel ρ t)) := by
    rw [LocalCode.forget_relabel]
  obtain ⟨hdA, blockA⟩ := routeTD_railBlock X R s true ρ t
  obtain ⟨hdA', blockA'⟩ := routeTD_railBlock X R s false ρ t
  have hdimN : (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeLetters X).bankN s M, true) ρ)) = (routeLetters X).dim ((routeLetters X).bankN s M) := by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hNn _)]
    exact (typedDimOf_typedName _ _ _ _).trans (routeTable_dim_old X R hNo)
  have hM := (routeLetters X).localCodePass_magic X.fixed X.finite (LocalCode.relabel ρ t)
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), (routeLetters X).dim ((routeLetters X).bankN s M), q, q,
    (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun i j y z => (routeLetters X).K.complexEmbedding ((routeLetters X).localCodePass
      (keyVariantReads D DL DR C X.fixed X.finite) (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, true) i j y z),
    fun i j y z => (routeLetters X).localPassage s (LocalCode.relabel ρ t) y i j z,
    fun i j y z => (routeLetters X).localPassage s (LocalCode.relabel ρ t) y i j z,
    fun y₁ y₂ z => (routeLetters X).K.complexEmbedding
      ((((routeLetters X).vacUnit s M)⁻¹ : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) *
        star ((routeLetters X).K.complexEmbedding
          ((routeLetters X).strandCoord s ((routeLetters X).bankN s M) z y₂ y₁)),
    hdimN, hdA, hdA', fun l k y z => ?_, blockA, blockA', ?_, ?_⟩
  · exact (routeLetters X).typedDatum_identified X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right
      X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
      (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (fun c => typedCouponTable (routeDatumAt X R).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R)
      ((routeLetters X).bankN s M, true) hNn hNo ρ t l k y z
  · intro y₁ y₂ z h₁ h₂ hz
    rw [hG y₁ y₂ z h₁ h₂ hz, map_mul, (routeLetters X).star_emb,
      ← (routeLetters X).strandCoord_bank_coord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩]
  · intro i j hi hj y₁ y₂ z h₁ h₂ hz
    have hcd : ∀ w : ℕ, (routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite)
        (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, true) i j w z =
          (routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite)
            (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, false) j i z w :=
      fun w => (routeLetters X).localCodePass_dual X.fixed X.finite _ hNo i j w z
    simp only [hcd]
    exact closure_square_smul (q := q) (p := (routeLetters X).Ts.size (LocalCode.forget t))
      (d := (routeLetters X).dim ((routeLetters X).bankN s M))
      ((routeLetters X).localPassage s (LocalCode.relabel ρ t))
      (fun a u v => (routeLetters X).K.complexEmbedding
        ((routeLetters X).strandCoord s ((routeLetters X).bankN s M) a u v))
      (fun j i a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).localCodePass
        (keyVariantReads D DL DR C X.fixed X.finite) (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, false)
          j i a' a))
      (fun f x l y => (routeLetters X).localPassage_reflect s _ f.isLt (lt_of_lt_of_eq l.isLt hpp)
        (lt_of_lt_of_eq y.isLt hpp) x.isLt)
      (fun f x l y => ((routeLetters X).localPassage_unitary s (LocalCode.relabel ρ t)).hermitian f
        ⟨l, lt_of_lt_of_eq l.isLt hpp⟩ ⟨y, lt_of_lt_of_eq y.isLt hpp⟩ x)
      (fun j i a' a => hM.selfAdjoint ((routeLetters X).bankN s M, false) hNo j i a' a)
      (fun j i a u v => (routeLetters X).localPassage_current_keeps X.fixed X.finite s _ M hpp j i a u v)
      _ ⟨i, hi⟩ ⟨j, hj⟩ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ⟨z, hz⟩

/-- **The closures of the charts of the route are natural at the typed datum** (Lemmas 14.24 and 14.37): at every key of
the closure label of a chart on the strand of a shore with the two rails of that strand as
output (the keys read by the closure entries of the island cores), at every lift. -/
theorem routeTD_close_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z) {s : Bool}
    {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R))
    (hv : v = [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).idx _ h)) := by
  obtain ⟨M, rfl, rfl⟩ := routeClosure_key X R h hv
  subst hv
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R s
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hsN : tablePerm D DL DR C X.fixed X.finite ((routeLetters X).bankN s M, true) = 1 := by
    rw [show ((routeLetters X).bankN s M, true) =
        (((routeLetters X).bankN s M, false).1, !((routeLetters X).bankN s M, false).2) from rfl,
      tablePerm_dual, EvenTableLetters.tablePerm_bank X.fixed X.finite s _ ⟨M, rfl⟩, inv_one]
  exact routeClose_liftNatural (routeCouponsAt X R) (routeTypedCouponsOf X R)
    (tablePerm_dual D DL DR C X.fixed X.finite) hB1 hf hfT h (routeNames_old X R _ hNo) hAn hsN
    (tablePerm_of_not_old X hAold true) (tablePerm_of_not_old X hAold false) fun ρ t =>
      routeTD_closeGateData X R s M ρ t _ fun y₁ y₂ z h₁ h₂ _ => by
        rw [(routeCouponsAt X R).idx_table]
        exact congrArg _ (routeClosure_entry X R s M z y₁ y₂ h₁ h₂)

/-- **The passages of the dual rails through the names off the old letters vanish** (Theorem 14.1): the strand blocks of
the table are zero off the old letters. -/
theorem routeRot_zero (sh : Bool) (z : Letter) (hzn : z.1 ∈ (routeKeyData X R).names)
    (hz : z.1 ∉ (routeLetters X).oldLetters) (o i : List ℕ) :
    (routeDatumAt X R).couponTable (routeRotIdx X R sh z) o i = 0 := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  rw [routeRotTable X R sh z hzn o i]
  unfold rotRailEntry
  rw [fit.pass]
  exact (routeLetters X).pass_of_not_old sh (dualLetter z) hz _ _ _ _

/-- **The passages of the dual rails of the route are natural at the typed datum** (Lemma 14.24):
the passage of the dual rail of a shore through a letter, the rail coupon read by the strips and the leaves of the
island cores, at every letter and every lift; through an old letter by its gate squares, off the old letters it
vanishes. -/
theorem routeTD_rot_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z) (sh : Bool)
    (z : Letter) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B ((routeDatumAt X R).tableCoupon f conj (routeRotIdx X R sh z)) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  rw [← hcz]
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  generalize canonLetter (routeKeyData X R).names z = z at hzn ⊢
  by_cases hz : z.1 ∈ (routeLetters X).oldLetters
  case neg =>
    exact routeRailZero_liftNatural (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite) hB1 hf hfT
      hAn (tablePerm_of_not_old X hAold true) (route_rot_in X R sh) (route_rot_out X R sh) z (routeRot_zero X R sh z hzn hz)
  refine routeRail_liftNatural (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite) hB1 hf hfT
    (a := ((routeTable X R).L.strand sh, true)) hAn (tablePerm_of_not_old X hAold true) (route_rot_in X R sh)
    (route_rot_out X R sh) z fun ρ t => ?_
  exact (routeLetters X).routeRail_swapGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right
    X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) sh
    ((routeTable X R).L.strand sh) hAn (fun w => by rw [tablePerm_of_not_old X hAold false]; rfl)
    (routeLabelledName_railIdentified X R _ hAn sh (Or.inl rfl)) ((routeTable X R).dim_strand sh) (routeDatumAt X R)
    (routeRotIdx X R sh) (routeTable X R) (fun b => congrFun fit.pass b) z hzn hz (routeTable_dim_old X R hz)
    (fun o i => routeRotTable X R sh z hzn o i) ρ t

end Route

end SymPlGH.Record.Direct
