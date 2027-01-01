module

public import SymPlGH.Paper.NoMirrorAccess
public import SymPlGH.Paper.ComponentTestSeveral
public import SymPlGH.Hardness.Ordinary.CableLiftProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# The component test with several arguments, without conjugate mirror images (Lemma 37.3(a))

Lemma 37.3(a) of the paper: the gadget values of a set `𝓕` of functions of bit vectors are
built from its members and the ternary equality by products, closings, rotations and
multiplication by numbers of the field; no conjugate mirror images are taken, and the field of
the values need not be closed under conjugation. The members are obtained from one insertable
list by pinning at two roots (lifted atoms of a width-two cable setting).

* `AtomAccessNM`, `atomAccessNM_of_lifted`: access of the palettes of atom readings (members,
  `eq3`, the zero binary) from lifted atoms, without mirrors.
* `atomPaletteAccessNM_of_frameActual`, `paletteAccessNM_frameActual_of_atoms`: the gadget
  binaries have access.
* `classify_frameZeroNM`, `chart_frameZeroNM`: the positive tests of the frame of the gadget
  binaries.
* `componentTest_pinnedPairNM`: conclusions (i)–(iii) of Lemma 31.7 for the limits of the gadget
  values with two legs; `const_of_pinnedPairNM_mem`: the last sentence.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Channel
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open SymPlGH.Complexity.Structured
open scoped Classical Matrix ComplexConjugate
local notation "Cube" => PlanarHom.Boolean.Cube

section NoMirrorAccess

variable {e d : ℕ}

/-- **Atom access without mirrors**: every finite palette whose left signatures are readings
of members of `pal`, of `eq3` or of the zero binary, with identities on the right, has access to
the host. -/
def AtomAccessNM {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ pal' : SymPlGH.Statement.Palette F.K d,
    (∀ σ ∈ pal'.left, ∃ f : Cycles.Tensor e, SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) →
    (∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) →
    AtomPaletteAccess host (exactPresentation F pal')

theorem atomPaletteAccessNM_of_frameActual {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccessNM host F pal cube)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {b : ℕ} (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, Ms l ∈ SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameActual F pal)
    (pal' : SymPlGH.Statement.Palette F.K d)
    (hleft : ∀ σ ∈ pal'.left, (∃ f : Cycles.Tensor e, SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) ∨
        ∃ l, σ = cubeSig F cube (Ms l))
    (hright : ∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    AtomPaletteAccess host (exactPresentation F pal') := by
  let ι := F.complexEmbedding
  choose f hf hfM using fun l => SymPlGH.Hardness.Sorted.Cycles.NoMirror.binCoord_mem_repSet (hMs l)
  have hS' : ∀ z ∈ coeffField F, z ∈ Set.range ι := fun z hz => RingHom.mem_fieldRange.mp hz
  choose Ls hLs hRe using fun l =>
    SymPlGH.Hardness.Sorted.Cycles.NoMirror.GenPal.realized_atoms (emb := ι) (cube := cube) (F := F.K) hS' (hf l)
  let base : List ((_ : ℕ) × Cycles.Tensor e) := (List.ofFn Ls).flatten
  have hbase : ∀ x ∈ base, SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal x.1 x.2 := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact hLs l x hxL
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e, SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal σ.arity f ∧
    ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor ι cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    SymPlGH.Hardness.Sorted.Cycles.NoMirror.atomTensor_mem hpal (Or.inr (Or.inl ⟨rfl, rfl⟩)) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨base.map (fun x => PumpOne.sigOf F cube x.1 x.2) ++ [eqSig] ++ atomSigs, [idSig F.K d] ++ pal'.right⟩
  have accQ : AtomPaletteAccess host (exactPresentation F Q) := by
    refine access Q (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
          exact ⟨x.2, hbase x hx, fun l hl =>
            PumpOne.signatureTensor_sigOf F cube x.1 x.2 (SymPlGH.Hardness.Sorted.Cycles.NoMirror.atomTensor_mem hpal (hbase x hx)) l hl⟩
        · rw [List.mem_singleton.mp hσ]
          exact ⟨eq3, Or.inr (Or.inl ⟨rfl, rfl⟩), fun l hl =>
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
      (fun a => PumpOne.sigOf_table F cube x.1 x.2 (SymPlGH.Hardness.Sorted.Cycles.NoMirror.atomTensor_mem hpal (hbase x hxb)) a)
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

/-- **Access of the balanced graphs over the binary gadget values** from atom access without
mirrors and the graph writer. -/
theorem paletteAccessNM_frameActual_of_atoms {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (writer : PumpOne.GraphHolantWriter F cube) (access : AtomAccessNM host F pal cube)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F) :
    ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0) := by
  intro b M hM
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    SymPlGH.Hardness.Sorted.Cycles.NoMirror.atomTensor_mem hpal (Or.inr (Or.inl ⟨rfl, rfl⟩)) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let pal' : SymPlGH.Statement.Palette F.K d := ⟨List.ofFn (fun l => cubeSig F cube (M l)) ++ [eqSig], [idSig F.K d]⟩
  have acc := atomPaletteAccessNM_of_frameActual host F pal cube access hpal M hM pal'
    (fun σ hσ => by
      rcases List.mem_append.mp hσ with hσ | hσ
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
        exact Or.inr ⟨l, rfl⟩
      · rw [List.mem_singleton.mp hσ]
        exact Or.inl ⟨eq3, Or.inr (Or.inl ⟨rfl, rfl⟩), fun l hl =>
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


end NoMirrorAccess

section Lifted

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

theorem atomAccessNM_of_lifted (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal n f → LiftedAtom S n f)
    (ident : LiftedIdentity S) {d : ℕ} (cube : Fin d ≃ Cube e) :
    AtomAccessNM host F pal cube := by
  intro pal' hleft hright
  have hl : ∀ i : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      SymPlGH.Hardness.Sorted.Cycles.NoMirror.AtomTensor pal (pal'.left.get i).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get i).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l :=
    fun i => hleft _ (List.get_mem _ _)
  choose f hf hfv using hl
  let lift (i : Fin pal'.left.length) : LiftedAtom S (pal'.left.get i).arity (f i) := atoms (hf i)
  let Lpal : Palette F.K S.D :=
    ⟨List.ofFn fun i => ⟨(pal'.left.get i).arity, (lift i).table⟩,
      pal'.right.map fun _ => ⟨2, ident.table⟩⟩
  let L : SymPlGH.Statement.Presentation S.D := exactPresentation F Lpal
  have getL : ∀ i : Fin L.palette.left.length,
      L.palette.left.get i = ⟨(pal'.left.get (Fin.cast List.length_ofFn i)).arity,
        (lift (Fin.cast List.length_ofFn i)).table⟩ :=
    fun i => List.get_ofFn _ i
  have lenR : L.palette.right.length = pal'.right.length := List.length_map _
  have mem_r : ∀ σ ∈ L.palette.right, σ = ⟨2, ident.table⟩ := by
    intro σ hσ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
    rfl
  have getR : ∀ i : Fin L.palette.right.length, L.palette.right.get i = ⟨2, ident.table⟩ :=
    fun i => mem_r _ (List.get_mem _ _)
  let drawLeft : ∀ i : Fin L.palette.left.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour false
      (L.palette.left.get i) := fun i => castCable (getL i).symm (lift _).draw
  let drawRight : ∀ i : Fin L.palette.right.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour true
      (L.palette.right.get i) := fun i => castCable (getR i).symm ident.draw
  have memL : ∀ σ ∈ L.palette.left, ∃ i : Fin pal'.left.length, σ = ⟨(pal'.left.get i).arity, (lift i).table⟩ := by
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
    exact ⟨i, rfl⟩
  have local₀ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₀ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₀ x hx
  have local₁ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₁ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₁ x hx
  let κ'' : Fin S.d' → Fin d := fun y => cube.symm (S.κ y)
  have fib : ∀ j, Fintype.card {i // κ'' i = j} = S.w := by
    intro j
    rw [← S.fib (cube j)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [κ'', Equiv.symm_apply_eq])
  have hL : ∀ i : Fin pal'.left.length,
      restrictDomainSignature (fun y => (S.emb y).val) ⟨(pal'.left.get i).arity, (lift i).table⟩ =
        Quotient.pullbackSignature κ'' ((S.w : F.K))⁻¹ (pal'.left.get i) := by
    intro i
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    apply F.complexEmbedding.injective
    simp only [Function.comp_def]
    rw [(lift i).restrict y, map_mul, map_pow, map_inv₀, map_natCast]
    congr 1
    have hlen : (List.ofFn fun j => S.κ (y j)).length = (pal'.left.get i).arity := by simp
    rw [hfv i _ hlen]
    unfold signatureTensor
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    congr 2
    funext j
    simp [κ'']
  have hR : ∀ σ ∈ pal'.right, restrictDomainSignature (fun y => (S.emb y).val) ⟨2, ident.table⟩ =
      Quotient.pullbackSignature κ'' 1 σ := by
    intro σ hσ
    obtain ⟨h2, hid⟩ := hright σ hσ
    obtain ⟨n, t⟩ := σ
    dsimp only at h2 hid
    subst h2
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    simp only [Function.comp_def]
    rw [ident.restrict y, one_pow, one_mul, hid]
    simp [κ'']
  have hmatch : restrictPresentation L (fun y : S.B₀ × S.B₁ => y)
      (fun x => (S.blockOf₀ (S.colour x 0), S.blockOf₁ (S.colour x 1))) (S.blockOf₀ S.c₀, S.blockOf₁ S.c₁) S.emb =
        Quotient.pullbackPresentation (exactPresentation F pal') κ'' S.w := by
    simp only [restrictPresentation, Quotient.pullbackPresentation, restrictDomainPalette, Quotient.pullbackPalette,
      L, Lpal, exactPresentation]
    congr 2
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get pal'.left, List.map_ofFn]
      congr 1
      funext i
      exact hL i
    · rw [List.map_map]
      exact List.map_congr_left fun σ hσ => hR σ hσ
  let recode : Program F.K L.K (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding L) :=
    (Program.ofPolytime L.bitEncoding (valueBitEncoding L) id (coordinates_to_bitized_value_polytime L)).comp
      (Program.ofPolytime (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
        L.bitEncoding (LinearMap.id : F.K →ₗ[ℚ] F.K)
        (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis L (LinearMap.id : F.K →ₗ[ℚ] F.K)))
  have hrecode : ∀ x, recode.run x = x := fun x => by
    simp only [recode, Program.comp_run, Program.ofPolytime_run]
    rfl
  exact atomPaletteAccess_of_pairCableLift host L (exactPresentation F pal') F S.M S.charge (RingHom.id F.K)
    S.colour S.blockOf₀ S.blockOf₁ drawLeft drawRight S.tie S.bt₀ S.bt₁ S.bridge S.tieId S.hbt₀ S.hbt₁
    S.bridgeRead S.zero₀ S.zero₁ S.bridgeZero local₀ local₁
    (fun i => castCable_conn _ _ (lift _).conn) (fun i => castCable_conn _ _ ident.conn)
    (fun i => castCable_balanced _ _ _ _ (lift _).bal) (fun i => castCable_balanced _ _ _ _ ident.bal)
    cable glue S.access recode hrecode S.c₀ S.c₁ S.emb κ'' S.w fib (by exact_mod_cast S.hw)
    hmatch

end Lifted

end SymPlGH.Hardness.Ordinary.Moments

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.IsingProbes SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor)
open PlanarHom.Structures Cycles SymPlGH
open scoped Classical Matrix

variable {e : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

theorem classify_frameZeroNM {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero F pal) SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero_ones →
      NonnegativeClass (Q.map (Rat.castHom ℝ)) := by
  intro Q pos symm member
  obtain ⟨b, M, hM, hsub⟩ := SymPlGH.Hardness.Sorted.Cycles.NoMirror.exists_mixed_allOnes F pal
  obtain ⟨query⟩ := access b M hM
  exact SymPlGH.Structure.Frame.classify_positive_mixedPoint_core host F M (fun _ => 0)
    (Fin.elim0 : Fin 0 → Fin 3 → Fin b) notHard (fun l => l.elim0) query Q pos symm (hsub member)

/-- **The positive tests of the frame of the binary gadget values without mirrors**, from the
uniform half point and the access of the gadget binaries to a host that is not #P-hard. -/
theorem chart_frameZeroNM {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero F pal) SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero_ones)
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero F pal) SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y :=
  chart_of_classify F (SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero F pal) SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero_ones (fun _ a _ b => SymPlGH.Hardness.Sorted.Cycles.NoMirror.frameZero_hadamard a b) half
    (classify_frameZeroNM host notHard F pal access)

end SymPlGH.Hardness.Sorted.PumpOne

namespace SymPlGH.Paper.ComponentTestNoMirror

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.Core SymPlGH
open SymPlGH.Paper.ComponentTestSeveral
local notation "Cube" => PlanarHom.Boolean.Cube
open scoped ComplexConjugate Matrix

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **Lemma 37.3(a), the component test with several arguments.** Let the host not be
#P-hard, let `S` be a width-two cable setting over an insertable list with access to the host,
and let `pal` be a set, finite or infinite, of functions of several bit vectors, each of which,
together with the ternary equality, the zero binary and the identity, is obtained from the list
by pinning at two roots (a lifted atom of `S`). No conjugate mirror images and no closure of the
field under conjugation are assumed: the gadget values are built from the members and the
ternary equality by products, closings, rotations and numbers of the field. If some limit `T`
of gadget values with two legs is an Ising product with couplings strictly between `0` and `1`,
then (i) the limits of gadget values with two legs form a tied Ising family, to which every
limit of nonzero trace belongs as a tied two-weight matrix diagonal in the Walsh basis; (ii) a
limit `u ū^T` with `u ≠ 0` has `u` a multiple of a character; (iii) a limit `u u^T` with `u`
real, nonnegative and nonzero has `u` constant. -/
theorem componentTest_pinnedPairNM (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, NoMirror.AtomTensor pal n f →
      Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S))
    (T : CubeMatrix e F.K) (member : T ∈ NoMirror.frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin e → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = NoMirror.frameZero F pal ∧
      (∀ Z ∈ NoMirror.frameZero F pal, Z.trace ≠ 0 →
        IsTiedProductDiagonal group (binaryFourier Z) ∧
          ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w) ∧
      (∀ Z ∈ NoMirror.frameZero F pal, ∀ U : Cube e → ℂ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
          ∃ (a : Cube e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x) ∧
      (∀ Z ∈ NoMirror.frameZero F pal, ∀ U : Cube e → ℝ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * U y) → (∀ x, 0 ≤ U x) → U ≠ 0 →
          ∀ x y, U x = U y) := by
  let cube : Fin (Fintype.card (Cube e)) ≃ Cube e := (Fintype.equivFin (Cube e)).symm
  have access := atomAccessNM_of_lifted SymPlGH.MixedRootedPair.pair_cable_cofacial
    SymPlGH.MixedRootedPair.pair_glue_cofacial S pal (fun hf => Classical.choice (atoms hf))
    (Classical.choice ident) cube
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := by
    intro n f hf l hl
    obtain ⟨A⟩ := atoms (Or.inl hf)
    exact A.mem_coeffField l hl
  have half := NoMirror.uniformHalf_mem_frameZero F pal T member r strict read
  obtain ⟨g, group, frame, onto, same⟩ := NoMirror.exists_frame_frameZero F pal half
    (PumpOne.chart_frameZeroNM host nonhard F pal half
      (paletteAccessNM_frameActual_of_atoms host F pal cube (Writer.graphHolantWriter F cube)
        access hpal))
  refine ⟨g, group, frame, onto, same, fun Z hZ trace => ?_, fun Z hZ U readZ hU => ?_,
    fun Z hZ U readZ nonneg hU => ?_⟩
  · exact tiedTwoWeight_of_frame frame (same ▸ hZ) trace
  · exact character_of_frame frame (same ▸ hZ) U readZ hU
  · exact const_of_frame frame (same ▸ hZ) U readZ nonneg hU

/-- **Lemma 37.3(a), last sentence.** Under the hypotheses of `componentTest_pinnedPairNM`, if
the function `(s, s') ↦ u(s) u(s')` of two bit vectors, `u` real and nonnegative, is a member,
then `u` is constant. -/
theorem const_of_pinnedPairNM_mem (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, NoMirror.AtomTensor pal n f →
      Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S))
    (T : CubeMatrix e F.K) (member : T ∈ NoMirror.frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ))
    (u : Cube e → ℝ) (nonneg : ∀ x, 0 ≤ u x)
    (hu : (fun l : List (Cube e) => ((u (l.getD 0 cube0) * u (l.getD 1 cube0) : ℝ) : ℂ)) ∈ pal 2) :
    ∀ x y, u x = u y := by
  by_cases zero : u = 0
  · intro x y; simp [zero]
  obtain ⟨-, -, -, -, -, -, -, constant⟩ :=
    componentTest_pinnedPairNM nonhard S pal atoms ident T member r strict read
  obtain ⟨A₀⟩ := atoms (Or.inl hu)
  have values := A₀.mem_coeffField
  choose A hA using fun x y => values [x, y] rfl
  have mem : (Matrix.of fun x y => A x y) ∈ NoMirror.frameZero F pal :=
    NoMirror.mem_frameZero_of_genPal (NoMirror.GenPal.atom hu) fun x y => by
      rw [Matrix.of_apply, hA x y]
  exact constant _ mem u (fun x y => by simp [hA x y]) nonneg zero

section Cables

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
  {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) PlanarCounting.Statement.Qbar}

/-- **Lemma 37.3(a) on the cables of a separated chart.** Fix a cable `b` of the chart (a triple
`(g, p, j)`) and an insertable list `R` with its labels `Lb`, the list carrying the codes of the
cables (`Eq3Index`). Let `pal` be a set, finite or infinite, of functions of several bit
vectors, each of which is the restriction to the cables over `b` of a function of cables realized
over the list (a lifted atom of the cable setting), up to the factor `w^{-n}`. No hypothesis is
made on the equality, the zero binary, the identity, on conjugate mirror images or on the field:
these are supplied by the cables. If some limit `T` of gadget values with two legs is an Ising
product with couplings strictly between `0` and `1`, then conclusions (i)–(iii) of Lemma 31.7
hold for the limits of gadget values with two legs. -/
theorem componentTest_cable (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard P)
    (Lb : ChartLabels L R) (ei : Eq3Index C R) (b : Cable C) (pal : ℕ → Set (Cycles.Tensor C.e))
    (members : ∀ {n : ℕ} {f : Cycles.Tensor C.e}, f ∈ pal n →
      Nonempty (LiftedAtom (cableSetting C Lb ei.toCodeIndex b) n f))
    (T : CubeMatrix C.e Lb.F.K) (member : T ∈ NoMirror.frameZero Lb.F pal)
    (r : Fin C.e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, Lb.F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin C.e → Fin g) (frame : TiedBinaryFrame group Lb.F.K),
      Function.Surjective group ∧ frame.matrices = NoMirror.frameZero Lb.F pal ∧
      (∀ Z ∈ NoMirror.frameZero Lb.F pal, Z.trace ≠ 0 →
        IsTiedProductDiagonal group (binaryFourier Z) ∧
          ∃ (c : Lb.F.K) (w : Fin g × Bool → Lb.F.K), Z = tiedTwoWeightMatrix group c w) ∧
      (∀ Z ∈ NoMirror.frameZero Lb.F pal, ∀ U : Cube C.e → ℂ,
        (∀ x y, Lb.F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
          ∃ (a : Cube C.e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x) ∧
      (∀ Z ∈ NoMirror.frameZero Lb.F pal, ∀ U : Cube C.e → ℝ,
        (∀ x y, Lb.F.complexEmbedding (Z x y) = U x * U y) → (∀ x, 0 ≤ U x) → U ≠ 0 →
          ∀ x y, U x = U y) := by
  refine componentTest_pinnedPairNM nonhard (cableSetting C Lb ei.toCodeIndex b) pal
    (fun {n f} hf => ?_) ⟨liftedIdentity C Lb ei.toBasicIndex b⟩ T member r strict read
  rcases hf with hf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact members hf
  · exact ⟨liftedEq3 C Lb ei b⟩
  · exact ⟨liftedZero C Lb ei.toBasicIndex b⟩

end Cables

end SymPlGH.Paper.ComponentTestNoMirror
