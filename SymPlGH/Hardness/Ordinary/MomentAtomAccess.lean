module

public import SymPlGH.Hardness.Sorted.CyclesRealizeAtoms
public import SymPlGH.Hardness.Sorted.FrameAccess
public import SymPlGH.Hardness.Sorted.HolantTiedPoint
public import SymPlGH.Hardness.Sorted.HolantSubPalette
public import SymPlGH.Hardness.Sorted.CyclesDrawn
public import SymPlGH.Hardness.Ordinary.Channel.UniversalBaseAccess

@[expose] public section

attribute [local simp] Function.swap

/-!
# Holant access of the atoms of a palette and the frame payments

Theorem 27.1, Lemmas 27.12 and 21.5, and
Lemma 37.2 and Section 37. The block palette of a
cable is reached at the Holant level: its atoms, their conjugate mirrors,
`eq3` and the zero binary form a plane Holant problem with the identity binary
on the right (`AtomAccess`). From it:

* `atomPaletteAccess_of_frameActual`: the atoms together with finitely many
  tied-free binaries of the frame have access, every tied-free binary being a
  plane gadget over atoms, mirrors, `eq3` and the zero binary
  (`GenPal.realized_atoms`);
* `paletteAccess_frameActual_of_atoms`: the balanced plane graphs over
  tied-free binaries reduce to the host (with the graph writer `GraphHolantWriter`),
  which gives the positive tests of the tied-free frame (Lemma 31.7,
  `chart_frameZero_of_atoms`);
* `HolantPointPayment`, `HolantTiedPayment`: the two payments of frame tables
  at the Holant level (a zero-free point of the all-ones component of the
  mixed frame of finitely many binaries of the palette; the tied tables of a
  group from its prime tied table, by the product maps), both given by the
  Holant product interpolation and the open graph writer
  (`holantPointPayment_of`, `holantTiedPayment_of`);
* `atomAccess_extend_point`: a zero-free point of the all-ones component of the
  tied-free frame is an atom with access;
* `baseAccess_of_atoms`: base access of Lemma 27.12 at the group of every tied
  binary frame of the tied-free frame.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Channel
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge
open scoped Classical Matrix ComplexConjugate

variable {e d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-! ### Atom access -/

/-- **Atom access**: the plane Holant problem of every finite palette over
the exact field `F` with atoms of `pal`, their conjugate mirrors, `eq3` and the
zero binary on the left (read through the complex embedding of `F` on the
cube colours) and the identity binary on the right reduces to the host. This
is base access (`Cycles.BaseAccess`) without the tied edges. -/
def AtomAccess {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ pal' : SymPlGH.Statement.Palette F.K d,
    (∀ σ ∈ pal'.left, ∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) →
    (∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) →
    AtomPaletteAccess host (exactPresentation F pal')

/-- The values of an atom tensor lie in the coefficient field. -/
theorem atomTensor_mem {S : Subfield ℂ} {pal : ℕ → Set (Cycles.Tensor e)} (hS : ∀ z ∈ S, conj z ∈ S)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n → f l ∈ S)
    {n : ℕ} {g : Cycles.Tensor e} (hg : AtomTensor pal n g) :
    ∀ l : List (Cube e), l.length = n → g l ∈ S := by
  intro l hl
  rcases hg with h | ⟨f₀, hf₀, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hpal h l hl
  · exact hS _ (hpal hf₀ _ (by rw [List.length_reverse]; exact hl))
  · unfold eq3; split_ifs <;> simp [S.one_mem, S.zero_mem]
  · exact S.zero_mem

/-- A cube matrix as a binary signature on the colours `Fin d`. -/
abbrev cubeSig (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (A : CubeMatrix e F.K) :
    SymPlGH.Statement.Signature F.K d :=
  ⟨2, fun a => A (cube (a 0)) (cube (a 1))⟩

/-- The identity binary on the colours. -/
abbrev idSig (K : Type) [Field K] (d : ℕ) : SymPlGH.Statement.Signature K d := ⟨2, fun a => if a 0 = a 1 then 1 else 0⟩

/-- The identity signature is binary with the identity table. -/
theorem idSig_right {K : Type} [Field K] :
    ∃ h : (idSig K d).arity = 2, ∀ x, (idSig K d).table x =
      if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0 := ⟨rfl, fun _ => rfl⟩

/-- **Atoms and tied-free binaries.** With atom access, a palette whose left
signatures are atom readings or finitely many tied-free binaries of the frame
(`frameActual`), with identity binaries on the right, has access: every
tied-free binary is realized over atoms, mirrors, `eq3` and the zero binary
(`GenPal.realized_atoms`), and realized signatures are added by
`atomPaletteAccess_extend_realized`. -/
theorem atomPaletteAccess_of_frameActual {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccess host F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {b : ℕ} (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, Ms l ∈ PumpOne.frameActual F pal)
    (pal' : SymPlGH.Statement.Palette F.K d)
    (hleft : ∀ σ ∈ pal'.left, (∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) ∨
        ∃ l, σ = cubeSig F cube (Ms l))
    (hright : ∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    AtomPaletteAccess host (exactPresentation F pal') := by
  let ι := F.complexEmbedding
  choose f hf hfM using fun l => binCoord_mem_repSet (hMs l)
  have hS' : ∀ z ∈ coeffField F, z ∈ Set.range ι := fun z hz => RingHom.mem_fieldRange.mp hz
  choose Ls hLs hRe using fun l =>
    GenPal.realized_atoms (emb := ι) (cube := cube) (F := F.K) hS' (hf l)
  let base : List ((_ : ℕ) × Cycles.Tensor e) := (List.ofFn Ls).flatten
  have hbase : ∀ x ∈ base, AtomTensor pal x.1 x.2 := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact hLs l x hxL
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
    ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor ι cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨base.map (fun x => PumpOne.sigOf F cube x.1 x.2) ++ [eqSig] ++ atomSigs, [idSig F.K d] ++ pal'.right⟩
  have accQ : AtomPaletteAccess host (exactPresentation F Q) := by
    refine access Q (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
          exact ⟨x.2, hbase x hx, fun l hl =>
            PumpOne.signatureTensor_sigOf F cube x.1 x.2 (atomTensor_mem hS hpal (hbase x hx)) l hl⟩
        · rw [List.mem_singleton.mp hσ]
          exact ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact of_decide_eq_true (List.mem_filter.mp hσ).2
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  have idR : IdentityRight Q := ⟨⟨0, by simp [paletteSide, Q]⟩, rfl, fun a => rfl⟩
  have realized : ∀ l, Realized cube ι Q 2 (f l) := by
    intro l
    refine hRe l Q idR fun x hx => ?_
    have hxb : x ∈ base := List.mem_flatten.mpr ⟨Ls l, List.mem_ofFn.mpr ⟨l, rfl⟩, hx⟩
    exact PumpOne.leftHas_of_mem cube ι Q (σ := PumpOne.sigOf F cube x.1 x.2)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hxb, rfl⟩)))
      (fun a => PumpOne.sigOf_table F cube x.1 x.2 (atomTensor_mem hS hpal (hbase x hxb)) a)
  let mSig : Fin b → SymPlGH.Statement.Signature F.K d := fun l => cubeSig F cube (Ms l)
  have acc2 := Cycles.atomPaletteAccess_extend_realized host (exactPresentation F Q) ι cube
    (List.ofFn mSig) (fun σ hσ => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
      refine ⟨f l, realized l, fun a => ?_⟩
      simp only [mSig, toB, List.ofFn_succ, List.ofFn_zero]
      exact (hfM l _ _).symm) accQ
  refine Cycles.atomPaletteAccess_of_subPalette host F (Q.extend (List.ofFn mSig) []) pal' (fun σ hσ => ?_)
    (fun σ hσ => ?_) acc2
  · rcases hleft σ hσ with hA | ⟨l, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hσ, decide_eq_true hA⟩))
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_right _ hσ)

/-- **Access of the balanced graphs over tied-free binaries** from atom access
and the graph writer Lemma 21.5. -/
theorem paletteAccess_frameActual_of_atoms {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (writer : PumpOne.GraphHolantWriter F cube) (access : AtomAccess host F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F) :
    ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ PumpOne.frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0) := by
  intro b M hM
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let pal' : SymPlGH.Statement.Palette F.K d := ⟨List.ofFn (fun l => cubeSig F cube (M l)) ++ [eqSig], [idSig F.K d]⟩
  have acc := atomPaletteAccess_of_frameActual host F pal cube access hS hpal M hM pal'
    (fun σ hσ => by
      rcases List.mem_append.mp hσ with hσ | hσ
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
        exact Or.inr ⟨l, rfl⟩
      · rw [List.mem_singleton.mp hσ]
        exact Or.inl ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
          PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩)
    (fun σ hσ => by rw [List.mem_singleton.mp hσ]; exact idSig_right)
  refine writer host M pal' (fun l => ⟨cubeSig F cube (M l), ?_, rfl, fun x => rfl⟩)
    ⟨eqSig, ?_, rfl, fun x => ?_⟩ ⟨idSig F.K d, ?_, rfl, fun x => rfl⟩ acc
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · apply F.complexEmbedding.injective
    show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
    rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
    simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
      EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp_all
  · exact List.mem_singleton_self _

/-- **The positive tests of the tied-free frame** from atom access, the graph
writer and the uniform half point (Lemma 31.7). -/
theorem chart_frameZero_of_atoms {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) (writer : PumpOne.GraphHolantWriter F cube)
    (access : AtomAccess host F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y :=
  PumpOne.chart_frameZero host notHard F pal half
    (paletteAccess_frameActual_of_atoms host F pal cube writer access hS hpal)

/-! ### The payments of frame tables -/

/-- **The payment of a frame point at the Holant level** (Lemmas 27.12 and 21.5):
a zero-free point of the all-ones component of the mixed frame of finitely
many binaries of a palette with access, with `eq3` and the identity binary,
is a further left signature with access. -/
def HolantPointPayment : Prop :=
  ∀ {h e d b : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d),
    (∃ σ ∈ pal.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0) →
    (∃ σ ∈ pal.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) →
    ∀ (Ms : Fin b → CubeMatrix e F.K),
      (∀ l, (⟨2, fun a => Ms l (cube (a 0)) (cube (a 1))⟩ : SymPlGH.Statement.Signature F.K d) ∈ pal.left) →
    ∀ (A : CubeMatrix e F.K),
      A ∈ matrixAllOnesComponent
        (mixedFrame {X | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ Ms l = X}
          (Set.range (Code.cycleTable Ms (Fin.elim0 : Fin 0 → Fin 3 → Fin b))))
        (mixedFrame_ones _ _) →
      (∀ x y, A x y ≠ 0) →
      AtomPaletteAccess host (exactPresentation F pal) →
      AtomPaletteAccess host (exactPresentation F
        (pal.extend [⟨2, fun a => A (cube (a 0)) (cube (a 1))⟩] []))

/-- **The payment of the tied tables at the Holant level** (Lemma 27.12): with
the prime tied table of a group on the left of a palette with access, every
finite family of tied tables of that group has access, by the product maps
of the prime tied table. -/
def HolantTiedPayment : Prop :=
  ∀ {h e d a : ℕ} {G : Type} [Fintype G] (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d),
    (∃ σ ∈ pal.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0) →
    (∃ σ ∈ pal.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) →
    ∀ (group : Fin e → G) (prime : G × Bool → ℕ), (∀ j, (prime j).Prime) → Function.Injective prime →
      (⟨2, fun a => (Matrix.of fun x y => tiedBinaryWeight group (fun j => (prime j : F.K)) x y)
          (cube (a 0)) (cube (a 1))⟩ : SymPlGH.Statement.Signature F.K d) ∈ pal.left →
      AtomPaletteAccess host (exactPresentation F pal) →
      ∀ weight : Fin a → G × Bool → F.K,
        AtomPaletteAccess host (exactPresentation F (pal.extend
          (List.ofFn fun j => ⟨2, fun a => (Matrix.of fun x y => tiedBinaryWeight group (weight j) x y)
            (cube (a 0)) (cube (a 1))⟩) []))

/-- The point payment from the Holant product interpolation and the open
graph writer (`Cycles.atomPaletteAccess_appendPoint_holant`). -/
theorem holantPointPayment_of (interp : HolantProductInterpolation) (writer : OpenGraphWriter) :
    HolantPointPayment :=
  fun host F cube pal idRight eqLeft Ms hMs A member zeroFree access =>
    atomPaletteAccess_appendPoint_holant interp writer host F cube pal idRight eqLeft Ms hMs A member
      zeroFree access

/-- The tied payment from the Holant product interpolation
(`Cycles.atomPaletteAccess_appendTied_of_prime_holant`). -/
theorem holantTiedPayment_of (interp : HolantProductInterpolation) : HolantTiedPayment :=
  fun host F cube pal idRight eqLeft group prime hprime separate hprimeSig access weight =>
    atomPaletteAccess_appendTied_of_prime_holant interp host F cube pal idRight eqLeft group prime hprime
      separate hprimeSig access weight

/-! ### Points and tied tables of the frame as atoms -/

/-- A signature reading a binary tensor that reads a cube matrix is the
signature of that matrix. -/
theorem eq_cubeSig {F : ExactFieldPresentation} {cube : Fin d ≃ Cube e}
    {σ : SymPlGH.Statement.Signature F.K d} {g : Cycles.Tensor e} {A : CubeMatrix e F.K}
    (hσ : ∀ l : List (Cube e), l.length = σ.arity → g l = signatureTensor F.complexEmbedding cube σ l)
    (har : σ.arity = 2) (hg : ∀ x y, g [x, y] = F.complexEmbedding (A x y)) :
    σ = cubeSig F cube A := by
  obtain ⟨n, t⟩ := σ
  dsimp only at har
  subst har
  congr 1
  funext a
  apply F.complexEmbedding.injective
  have h := hσ [cube (a 0), cube (a 1)] rfl
  rw [hg] at h
  show F.complexEmbedding (t a) = F.complexEmbedding (A (cube (a 0)) (cube (a 1)))
  rw [h]
  unfold signatureTensor
  rw [dite_eq_left_of_eq_true (eq_true (by rfl :
    [cube (a 0), cube (a 1)].length = (⟨2, t⟩ : SymPlGH.Statement.Signature F.K d).arity))]
  congr 2
  funext i
  fin_cases i <;> simp

/-- An atom reading of a palette `pal` whose atoms are those of `core` and one
binary reading the cube matrix `A` (with its conjugate mirror equal to it) is
an atom reading of `core` or the signature of `A`. -/
theorem atomSig_cases {F : ExactFieldPresentation} {cube : Fin d ≃ Cube e}
    {pal core : ℕ → Set (Cycles.Tensor e)} {A : CubeMatrix e F.K}
    (hsplit : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n →
      f ∈ core n ∨ (n = 2 ∧ ∀ x y, f [x, y] = F.complexEmbedding (A x y)))
    (hmir : ∀ x y, conj (F.complexEmbedding (A y x)) = F.complexEmbedding (A x y))
    {σ : SymPlGH.Statement.Signature F.K d} {f : Cycles.Tensor e} (hf : AtomTensor pal σ.arity f)
    (hσ : ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) :
    AtomTensor core σ.arity f ∨ σ = cubeSig F cube A := by
  rcases hf with h | ⟨f₀, hf₀, rfl⟩ | h | h
  · rcases hsplit h with h | ⟨har, hA⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (eq_cubeSig hσ har hA)
  · rcases hsplit hf₀ with h | ⟨har, hA⟩
    · exact Or.inl (Or.inr (Or.inl ⟨f₀, h, rfl⟩))
    · exact Or.inr (eq_cubeSig hσ har fun x y => by
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, hA, hmir])
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

/-- **A zero-free point of the tied-free frame is an atom with access**
(Lemma 21.5, the isotropic binary of Lemma 37.3): if the atoms of `pal` are those of
`core` and one binary reading `A`, a zero-free point of the all-ones component
of the tied-free frame of `core` equal to its conjugate mirror, then atom
access of `core` gives atom access of `pal`, by the point payment. -/
theorem atomAccess_extend_point (point : HolantPointPayment) {h : ℕ}
    (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (core pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccess host F core cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hcore : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ core n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (A : CubeMatrix e F.K) (hA : A ∈ matrixAllOnesComponent (frameZero F core) frameZero_ones)
    (zeroFree : ∀ x y, A x y ≠ 0)
    (hmir : ∀ x y, conj (F.complexEmbedding (A y x)) = F.complexEmbedding (A x y))
    (hsplit : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n →
      f ∈ core n ∨ (n = 2 ∧ ∀ x y, f [x, y] = F.complexEmbedding (A x y))) :
    AtomAccess host F pal cube := by
  intro pal' hleft hright
  obtain ⟨b, Ms, hMs, hsub⟩ := PumpOne.exists_mixed_allOnes F core
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hcore (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let IsCoreSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e,
    AtomTensor core σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l
  let coreSigs := pal'.left.filter fun σ => decide (IsCoreSig σ)
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨List.ofFn (fun l => cubeSig F cube (Ms l)) ++ [eqSig] ++ coreSigs, [idSig F.K d] ++ pal'.right⟩
  have accQ : AtomPaletteAccess host (exactPresentation F Q) := by
    refine atomPaletteAccess_of_frameActual host F core cube access hS hcore Ms hMs Q
      (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
          exact Or.inr ⟨l, rfl⟩
        · rw [List.mem_singleton.mp hσ]
          exact Or.inl ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact Or.inl (of_decide_eq_true (List.mem_filter.mp hσ).2)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  have acc2 := point host F cube Q ⟨idSig F.K d, List.mem_append_left _ (List.mem_singleton_self _),
      rfl, fun x => rfl⟩
    ⟨eqSig, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl,
      fun x => by
        apply F.complexEmbedding.injective
        show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
        rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
        simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
          EmbeddingLike.apply_eq_iff_eq]
        split_ifs <;> simp_all⟩
    Ms (fun l => List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)))
    A (hsub hA) zeroFree accQ
  refine Cycles.atomPaletteAccess_of_subPalette host F _ pal' (fun σ hσ => ?_) (fun σ hσ => ?_) acc2
  · obtain ⟨f, hf, hσf⟩ := hleft σ hσ
    rcases atomSig_cases hsplit hmir hf hσf with hc | rfl
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hσ, decide_eq_true ⟨f, hc, hσf⟩⟩))
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_left _ (List.mem_append_right _ hσ)

/-- **Base access from atom access** (Lemma 27.12) at the group of a tied binary
frame of the tied-free frame: the prime tied table of the group is a
zero-free point of the all-ones component of the tied-free frame
(`classTied_mem_component`), paid by the point payment; every tied table with
weights in the field, the zero binary included, is paid by the tied payment. -/
theorem baseAccess_of_atoms (point : HolantPointPayment) (tied : HolantTiedPayment) {h : ℕ}
    (host : SymPlGH.GHStatement.Presentation h) (he : 0 < e) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) (access : AtomAccess host F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {m : ℕ} (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F pal) :
    BaseAccess host grp F pal cube := by
  intro pal' hleft hright
  have hl : ∀ j : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      BaseTensor grp (coeffField F) pal (pal'.left.get j).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get j).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get j) l :=
    fun j => hleft _ (List.get_mem _ _)
  choose f hfB hfv using hl
  obtain ⟨b, Ms, hMs, hsub⟩ := PumpOne.exists_mixed_allOnes F pal
  obtain ⟨prime, hprime, separate⟩ := exists_tiedGridPrimes (Fin m)
  let A : CubeMatrix e F.K := Matrix.of fun x y => tiedBinaryWeight grp (fun j => (prime j : F.K)) x y
  have live (x y : Cube e) : A x y ≠ 0 := by
    simp only [A, Matrix.of_apply, tiedBinaryWeight]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (hprime _).ne_zero)
  have hA0 : A ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones := by
    have := classTied_mem_component F pal grp frame hframe (frameZero F pal) frameZero_ones
      (fun _ a _ b => frameZero_hadamard a b) le_rfl 1 (fun j => (prime j : F.K))
    have eq : (fun x y => 1 * tiedBinaryWeight grp (fun j => (prime j : F.K)) x y) = A := by
      funext x y
      simp [A]
    rwa [eq] at this
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e,
    AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨List.ofFn (fun l => cubeSig F cube (Ms l)) ++ [eqSig] ++ atomSigs, [idSig F.K d] ++ pal'.right⟩
  have idR : ∃ σ ∈ Q.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0 :=
    ⟨idSig F.K d, List.mem_append_left _ (List.mem_singleton_self _), rfl, fun x => rfl⟩
  have eqL : ∃ σ ∈ Q.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 :=
    ⟨eqSig, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl,
      fun x => by
        apply F.complexEmbedding.injective
        show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
        rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
        simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
          EmbeddingLike.apply_eq_iff_eq]
        split_ifs <;> simp_all⟩
  have accQ : AtomPaletteAccess host (exactPresentation F Q) := by
    refine atomPaletteAccess_of_frameActual host F pal cube access hS hpal Ms hMs Q
      (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
          exact Or.inr ⟨l, rfl⟩
        · rw [List.mem_singleton.mp hσ]
          exact Or.inl ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact Or.inl (of_decide_eq_true (List.mem_filter.mp hσ).2)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  let Q1 := Q.extend [cubeSig F cube A] []
  have acc1 : AtomPaletteAccess host (exactPresentation F Q1) :=
    point host F cube Q idR eqL Ms
      (fun l => List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)))
      A (hsub hA0) live accQ
  let weight : Fin pal'.left.length → Fin m × Bool → F.K := fun j => weightOf (F := F) grp (f j)
  have acc2 := tied host F cube Q1
    (by obtain ⟨σ, hσ, rest⟩ := idR; exact ⟨σ, List.mem_append_left _ hσ, rest⟩)
    (by obtain ⟨σ, hσ, rest⟩ := eqL; exact ⟨σ, List.mem_append_left _ hσ, rest⟩)
    grp prime hprime separate (List.mem_append_right _ (List.mem_singleton_self _)) acc1 weight
  have tiedZero : ∀ x y, tiedEdge grp (fun _ _ => (0 : ℂ)) x y = 0 := by
    intro x y
    simp only [tiedEdge, tiedWeight, Matrix.of_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, he⟩) rfl, zero_mul]
  refine Cycles.atomPaletteAccess_of_subPalette host F _ pal' (fun σ hσ => ?_) (fun σ hσ => ?_) acc2
  · obtain ⟨j, rfl⟩ := List.get_of_mem hσ
    have tiedCase : ∀ w : Fin m → Bool → ℂ, (∀ g t, w g t ∈ coeffField F) →
        (pal'.left.get j).arity = 2 → (∀ x y, f j [x, y] = tiedEdge grp w x y) →
        pal'.left.get j ∈ (Q1.extend (List.ofFn fun j =>
          (⟨2, fun a => (Matrix.of fun x y => tiedBinaryWeight grp (weight j) x y)
            (cube (a 0)) (cube (a 1))⟩ : SymPlGH.Statement.Signature F.K d)) []).left := by
      intro w hw har hfw
      refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, ?_⟩)
      exact (eq_cubeSig (hfv j) har fun x y => by
        rw [Matrix.of_apply, weightOf_spec grp (f j) w hw hfw]).symm
    rcases hfB j with hp | ⟨f₀, hf₀, hmir⟩ | ⟨h3, heq⟩ | ⟨h2, hzero⟩ | ⟨h2, w, hw, htied⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hσ, decide_eq_true ⟨f j, Or.inl hp, hfv j⟩⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hσ,
          decide_eq_true ⟨f j, Or.inr (Or.inl ⟨f₀, hf₀, hmir⟩), hfv j⟩⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hσ,
          decide_eq_true ⟨f j, Or.inr (Or.inr (Or.inl ⟨h3, heq⟩)), hfv j⟩⟩)))
    · exact tiedCase (fun _ _ => 0) (fun _ _ => zero_mem _) h2 (fun x y => by rw [hzero, tiedZero])
    · exact tiedCase w hw h2 (fun x y => by rw [htied]; rfl)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hσ))

end SymPlGH.Hardness.Ordinary.Moments
