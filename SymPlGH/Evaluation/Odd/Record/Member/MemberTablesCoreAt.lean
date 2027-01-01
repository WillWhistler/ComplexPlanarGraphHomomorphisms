module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberTablesCore
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMembersAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt

/-!
# The pieces of the tables of the cut members at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action:

* **the generators of the empty word**: a state of the empty word is a multiple `c_g` of the cut unit (`unit_scalar`,
  `PhaseComp.genScalar`); the exponent product of an exponent list is `∏_g c_g^{k_g}` times the exponent product of
  the generators of nonempty words with their exponents (`PhaseComp.expState_heq_wordGens`), on the same word with the
  same classes (`PhaseComp.expWord_wordGens`, `PhaseComp.expColours_wordGens`); so the cut member of a canonical
  placement is the same multiple of the cut member for the generators of nonempty words
  (`PhaseComp.cutMember_wordGens`);
* **the empty word of pieces**: every member is a constant there, and the tables of the members are fixed tables of the
  family of projected coordinate vectors (`PhaseComp.coordFam`, `PhaseComp.entries_nil`);
* the entry of a member is carried along an equality of words with its corner and its member
  (`PhaseComp.transport_entry`, `PhaseComp.corner_heq_of_cls`, `PhaseComp.cornerCut_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg CheckProgram
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (repColours)
open VerShared (repWord opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## Scalar multiples and the cut by a corner -/

/-- The action of a multiple of a state at the unit. -/
theorem atUnit_act_smul (U : List (Fin V.pieces)) (c : L.K) (y : R.OMap (A.nw []) (A.nw U)) :
    atUnit (R.regAlgebra laws) (A.act U (c • y)) = c • atUnit (R.regAlgebra laws) (A.act U y) := by
  rw [map_smul]
  exact atUnit_smul _ c _

/-- The product of the neutral algebra is linear in its second factor. -/
theorem wordProd_val_smul_right {U : List (Fin V.pieces)} (p q q' : C.NMor [] U) (c : L.K) (h : q.1 = c • q'.1) :
    (wordProd p q).1 = c • (wordProd p q').1 := by
  change ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws p.1 q.1)) =
    c • ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws p.1 q'.1))
  rw [h, otensor_smul_right, ocast_smul, ocomp_smul_right]

/-- The product of the neutral algebra is linear in its first factor. -/
theorem wordProd_val_smul_left {U : List (Fin V.pieces)} (p p' q : C.NMor [] U) (c : L.K) (h : p.1 = c • p'.1) :
    (wordProd p q).1 = c • (wordProd p' q).1 := by
  change ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws p.1 q.1)) =
    c • ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws p'.1 q.1))
  rw [h, otensor_smul_left, ocast_smul, ocomp_smul_right]

/-- **The cut by a corner is linear**: `D (c m) D = c (D m D)`. -/
theorem cornerCut_val_smul {U : List (Fin V.pieces)} (D m m' : C.NMor [] U) (c : L.K) (h : m.1 = c • m'.1) :
    (cornerCut D m).1 = c • (cornerCut D m').1 :=
  wordProd_val_smul_left _ _ D c (wordProd_val_smul_right D m m' c h)

/-! ## The generators of nonempty words -/

section Gens

variable {Cl : Type} {letterOf : Cl → Fin V.pieces}

/-- The generators of nonempty words. -/
abbrev wordGens (gens : List (C.ColouredGen Cl letterOf)) : List (C.ColouredGen Cl letterOf) :=
  gens.filter fun g => !g.word.isEmpty

/-- The flags of the generators of nonempty words. -/
abbrev wordFlags (gens : List (C.ColouredGen Cl letterOf)) : List Bool :=
  gens.map fun g => !g.word.isEmpty

/-- **The exponents of the generators of nonempty words.** -/
def wordExps (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ) : List ℕ :=
  (((wordFlags gens).zip ks).filter fun p => p.1).map Prod.snd

/-- The exponents of the non-empty generators: a generator with empty word drops its exponent,
otherwise the exponent is kept. -/
theorem wordExps_cons (g : C.ColouredGen Cl letterOf) (gs : List (C.ColouredGen Cl letterOf)) (k : ℕ)
    (ks : List ℕ) : wordExps (g :: gs) (k :: ks) = if g.word.isEmpty then wordExps gs ks else k :: wordExps gs ks := by
  by_cases h : g.word.isEmpty <;> simp [wordExps, h]

/-- With no exponents, the list of word exponents is empty. -/
theorem wordExps_nil_right (gens : List (C.ColouredGen Cl letterOf)) : wordExps gens [] = [] := by
  simp [wordExps]

/-- The generators with non-empty words: a generator with empty word is dropped, otherwise kept. -/
theorem wordGens_cons (g : C.ColouredGen Cl letterOf) (gs : List (C.ColouredGen Cl letterOf)) :
    wordGens (g :: gs) = if g.word.isEmpty then wordGens gs else g :: wordGens gs := by
  by_cases h : g.word.isEmpty <;> simp [wordGens, h]

/-- For exponents matching the generators in length, the word exponents and the word generators have
the same length. -/
theorem length_wordExps : ∀ (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ), ks.length = gens.length →
    (wordExps gens ks).length = (wordGens gens).length
  | [], [], _ => by simp [wordExps]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | g :: gs, k :: ks, h => by
    have ih := length_wordExps gs ks (by simpa using h)
    rw [wordExps_cons, wordGens_cons]
    by_cases hg : g.word.isEmpty <;> simp [hg, ih]

/-- Repeating the empty word gives the empty word. -/
theorem repWord_nil : ∀ k : ℕ, repWord ([] : List (Fin V.pieces)) k = []
  | 0 => rfl
  | k + 1 => by rw [repWord, repWord_nil k, List.append_nil]

/-- Repeating the empty colour list gives the empty list. -/
theorem repColours_nil : ∀ k : ℕ, repColours ([] : List Cl) k = []
  | 0 => rfl
  | k + 1 => by rw [repColours, repColours_nil k, List.append_nil]

/-- The exponentiated word with no exponents is empty. -/
theorem expWord_nil_right : ∀ gens : List (C.ColouredGen Cl letterOf), expWord gens [] = []
  | [] => rfl
  | _ :: _ => rfl

/-- The exponentiated colours with no exponents are empty. -/
theorem expColours_nil_right : ∀ gens : List (C.ColouredGen Cl letterOf), expColours gens [] = []
  | [] => rfl
  | _ :: _ => rfl

/-- **The exponent word of the generators of nonempty words** is the exponent word. -/
theorem expWord_wordGens : ∀ (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    expWord gens ks = expWord (wordGens gens) (wordExps gens ks)
  | [], _ => rfl
  | g :: gs, [] => by rw [wordExps_nil_right, expWord_nil_right, expWord_nil_right]
  | g :: gs, k :: ks => by
    rw [wordExps_cons, wordGens_cons]
    by_cases hg : g.word.isEmpty
    · have hw : g.word = [] := List.isEmpty_iff.mp hg
      simp only [hg, ↓reduceIte]
      show repWord g.word k ++ expWord gs ks = _
      rw [hw, repWord_nil, List.nil_append]
      exact expWord_wordGens gs ks
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      show repWord g.word k ++ expWord gs ks = repWord g.word k ++ expWord (wordGens gs) (wordExps gs ks)
      rw [expWord_wordGens gs ks]

/-- **The classes of the exponent word of the generators of nonempty words** are the classes of the exponent word. -/
theorem expColours_wordGens : ∀ (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    expColours gens ks = expColours (wordGens gens) (wordExps gens ks)
  | [], _ => rfl
  | g :: gs, [] => by rw [wordExps_nil_right, expColours_nil_right, expColours_nil_right]
  | g :: gs, k :: ks => by
    rw [wordExps_cons, wordGens_cons]
    by_cases hg : g.word.isEmpty
    · have hw : g.word = [] := List.isEmpty_iff.mp hg
      have hc : List.ofFn g.colour = [] := List.ofFn_eq_nil_iff.mpr (by rw [hw]; rfl)
      simp only [hg, ↓reduceIte]
      show repColours (List.ofFn g.colour) k ++ expColours gs ks = _
      rw [hc, repColours_nil, List.nil_append]
      exact expColours_wordGens gs ks
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      show repColours (List.ofFn g.colour) k ++ expColours gs ks =
        repColours (List.ofFn g.colour) k ++ expColours (wordGens gs) (wordExps gs ks)
      rw [expColours_wordGens gs ks]

/-! ## The scalars of the generators of the empty word -/

/-- **A state of the empty word is a multiple of the cut unit** (the scalars of the empty word, `unit_scalar`). -/
theorem exists_nil_scalar {w : List (Fin V.pieces)} (hw : w = []) (f : C.NMor [] w) :
    ∃ c : L.K, HEq f.1 (c • (NMor.id C []).1) := by
  subst hw
  obtain ⟨c, hc⟩ := C.unit_scalar f.1 f.2
  exact ⟨c, heq_of_eq hc⟩

/-- **The scalar of a generator**: its state as a multiple of the cut unit when its word is empty, and `1`
otherwise. -/
def genScalar (g : C.ColouredGen Cl letterOf) : L.K :=
  if h : g.word = [] then Classical.choose (exists_nil_scalar h g.state) else 1

/-- A generator with empty word has as state the multiple `genScalar g` of the identity of the empty
word. -/
theorem genScalar_spec (g : C.ColouredGen Cl letterOf) (h : g.word = []) :
    HEq g.state.1 (genScalar g • (NMor.id C []).1) := by
  rw [genScalar, dite_eq_left h]
  exact Classical.choose_spec (exists_nil_scalar h g.state)

/-- A generator with non-empty word has scalar `1`. -/
theorem genScalar_of_ne (g : C.ColouredGen Cl letterOf) (h : g.word ≠ []) : genScalar g = 1 := by
  rw [genScalar, dite_eq_right h]

/-- **The scalar of an exponent list**: the product of the powers of the scalars of the generators. -/
def expScalar (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ) : L.K :=
  (((gens.map genScalar).zip ks).map fun p => p.1 ^ p.2).prod

/-- The exponentiated scalar of `g :: gs` with exponents `k :: ks` is `genScalar g ^ k` times that
of `gs` and `ks`. -/
theorem expScalar_cons (g : C.ColouredGen Cl letterOf) (gs : List (C.ColouredGen Cl letterOf)) (k : ℕ)
    (ks : List ℕ) : expScalar (g :: gs) (k :: ks) = genScalar g ^ k * expScalar gs ks := by
  simp [expScalar]

/-- The exponentiated scalar of no generators is `1`. -/
theorem expScalar_nil_left (ks : List ℕ) : expScalar ([] : List (C.ColouredGen Cl letterOf)) ks = 1 := by
  simp [expScalar]

/-- The exponentiated scalar with no exponents is `1`. -/
theorem expScalar_nil_right (gens : List (C.ColouredGen Cl letterOf)) : expScalar gens [] = 1 := by
  simp [expScalar]

/-! ## The exponent product -/

/-- Scalar multiplication respects heterogeneous equality of states along an equality of piece
words. -/
theorem heq_smul {K K' : List (Fin V.pieces)} (h : K = K') (c : L.K) {x : R.OMap (A.nw []) (A.nw K)}
    {y : R.OMap (A.nw []) (A.nw K')} (hxy : HEq x y) : HEq (c • x) (c • y) := by
  subst h
  cases hxy
  rfl

/-- **A multiple of the cut unit of the empty word, tensored on the left of an actual state**, is the multiple of the
state. -/
theorem tensor_heq_of_nil (hA : A.Laws) {W U : List (Fin V.pieces)} (hW : W = []) (x : C.NMor [] W) (c : L.K)
    (hx : HEq x.1 (c • (NMor.id C []).1)) (y : C.NMor [] U) : HEq (x.tensor y).1 (c • y.1) := by
  subst hW
  obtain ⟨xv, hxv⟩ := x
  have hxe : xv = c • (NMor.id C []).1 := eq_of_heq hx
  subst hxe
  have hb := C.actual_bimodule y.1 y.2
  have hc : ocut R C.comp y.1 = y.1 := C.actual_cut _ _ y.1 y.2
  change HEq (ocast R (A.nw_append [] []).symm (A.nw_append [] U).symm
    (otensor laws (c • ocut R C.comp (A.projWord [])) y.1)) (c • y.1)
  rw [otensor_smul_left, otensor_ocut_left laws C.comp_central, hA.projWord_nil, otensor_ocast_left laws,
    oid_nil_otensor laws _ hb.1, ocut_ocast, hc, ocast_smul, ocast_ocast]
  exact heq_smul (K := [] ++ U) (K' := U) rfl c (heq_ocast _ _ y.1)

/-- **The tensor powers of a multiple of the cut unit** are the powers of the multiple. -/
theorem repState_heq_of_nil (hA : A.Laws) {w : List (Fin V.pieces)} (hw : w = []) (f : C.NMor [] w) (c : L.K)
    (hf : HEq f.1 (c • (NMor.id C []).1)) :
    ∀ k : ℕ, HEq (repState C f k).1 (c ^ k • (NMor.id C []).1)
  | 0 => by
    rw [pow_zero, one_smul]
    exact HEq.rfl
  | k + 1 => by
    have ih := repState_heq_of_nil hA hw f c hf k
    have hrep : repWord w k = [] := by rw [hw]; exact repWord_nil k
    refine (tensor_heq_of_nil hA hw f c hf (repState C f k)).trans ?_
    refine (heq_smul hrep c ih).trans (heq_of_eq ?_)
    rw [smul_smul, ← pow_succ']

/-- The exponentiated state with no exponents is the identity of the empty word. -/
theorem expState_nil_right_heq : ∀ gens : List (C.ColouredGen Cl letterOf),
    HEq (expState C gens []).1 (NMor.id C []).1
  | [] => HEq.rfl
  | _ :: _ => HEq.rfl

/-- **The exponent product** is the scalar of the exponent list times the exponent product of the generators of
nonempty words. -/
theorem expState_heq_wordGens (hA : A.Laws) : ∀ (gens : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    HEq (expState C gens ks).1 (expScalar gens ks • (expState C (wordGens gens) (wordExps gens ks)).1)
  | [], ks => by
    rw [expScalar_nil_left, one_smul]
    exact HEq.rfl
  | g :: gs, [] => by
    rw [expScalar_nil_right, one_smul, wordExps_nil_right]
    exact (expState_nil_right_heq _).trans (expState_nil_right_heq _).symm
  | g :: gs, k :: ks => by
    have ih := expState_heq_wordGens hA gs ks
    have hw := expWord_wordGens gs ks
    rw [expScalar_cons]
    change HEq ((repState C g.state k).tensor (expState C gs ks)).1 _
    by_cases hg : g.word = []
    · have hge : g.word.isEmpty = true := List.isEmpty_iff.mpr hg
      have hrep : repWord g.word k = [] := by rw [hg]; exact repWord_nil k
      have hx := repState_heq_of_nil hA hg g.state (genScalar g) (genScalar_spec g hg) k
      rw [wordGens_cons, wordExps_cons, ite_eq_left hge, ite_eq_left hge]
      exact (tensor_heq_of_nil hA hrep _ _ hx (expState C gs ks)).trans
        ((heq_smul hw _ ih).trans (heq_of_eq (smul_smul _ _ _)))
    · have hge : g.word.isEmpty = false := by simpa [List.isEmpty_iff] using hg
      rw [genScalar_of_ne g hg, one_pow, one_mul, wordGens_cons, wordExps_cons, ite_eq_right (by simp [hge]),
        ite_eq_right (by simp [hge])]
      change HEq _ (expScalar gs ks • ((repState C g.state k).tensor
        (expState C (wordGens gs) (wordExps gs ks))).1)
      have e : expScalar gs ks • ((repState C g.state k).tensor (expState C (wordGens gs) (wordExps gs ks))).1 =
          ocast R (A.nw_append _ _).symm (A.nw_append _ _).symm (otensor laws (repState C g.state k).1
            (expScalar gs ks • (expState C (wordGens gs) (wordExps gs ks)).1)) := by
        change expScalar gs ks • ocast R _ _ (otensor laws (repState C g.state k).1
          (expState C (wordGens gs) (wordExps gs ks)).1) = _
        rw [otensor_smul_right, ocast_smul]
      rw [e]
      change HEq (ocast R (A.nw_append _ _).symm (A.nw_append _ _).symm
        (otensor laws (repState C g.state k).1 (expState C gs ks).1)) _
      exact (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl (congrArg A.nw hw) HEq.rfl ih).trans
        (heq_ocast _ _ _).symm)

/-! ## The cut members -/

/-- **A placed state that is a multiple of another** gives the same multiple of the cut member, for equal words. -/
theorem placement_smul {w w' : List (Fin V.pieces)} (hw : w = w') (U : List (Fin V.pieces)) (ord : List ℕ)
    (x : C.NMor [] w) (x' : C.NMor [] w') (c : L.K) (hx : HEq x.1 (c • x'.1)) (D : C.NMor [] U) :
    (((routeMor C w U ord).map fun φ => φ.comp x).map fun m => (cornerCut D m).1).getD 0 =
      c • (((routeMor C w' U ord).map fun φ => φ.comp x').map fun m => (cornerCut D m).1).getD 0 := by
  subst hw
  have hxe : x.1 = c • x'.1 := eq_of_heq hx
  cases routeMor C w U ord with
  | none => exact (smul_zero c).symm
  | some φ =>
    show (cornerCut D (φ.comp x)).1 = c • (cornerCut D (φ.comp x')).1
    refine cornerCut_val_smul D _ _ c ?_
    show ocomp laws φ.1 x.1 = c • ocomp laws φ.1 x'.1
    rw [hxe, ocomp_smul_right]

/-- **The cut member of a member with generators of the empty word** (Section 15): the scalar of its
exponent list times the cut member of the generators of nonempty words with their exponents. -/
theorem cutMember_wordGens (hA : A.Laws) [Fintype Cl] [DecidableEq Cl] (U : List (Fin V.pieces))
    (cls : Fin U.length → Cl) (gens : List (C.ColouredGen Cl letterOf)) (D : C.NMor [] U)
    (n : Fin gens.length → ℕ) (b : Cl → Bool) (n' : Fin (wordGens gens).length → ℕ)
    (hn' : List.ofFn n' = wordExps gens (List.ofFn n)) :
    ((canonicalPlacement C U cls gens (n, b)).map fun m => (cornerCut D m).1).getD 0 =
      expScalar gens (List.ofFn n) •
        ((canonicalPlacement C U cls (wordGens gens) (n', b)).map fun m => (cornerCut D m).1).getD 0 := by
  simp only [canonicalPlacement]
  rw [hn', ← expColours_wordGens gens (List.ofFn n)]
  split_ifs with h
  · exact placement_smul (expWord_wordGens gens (List.ofFn n)) U _ _ _ _
      (expState_heq_wordGens hA gens (List.ofFn n)) D
  · exact (smul_zero _).symm

end Gens

/-! ## The empty word -/

section EmptyWord

variable (C) {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}

/-- **The family of the projected coordinate vectors of a word**, numbered. -/
def coordFam (U : List (Fin V.pieces)) (D : C.NMor [] U) :
    Fin (Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base))) →
      Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  fun j => stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
    (Pi.single ((Fintype.equivFin _).symm j) 1)

variable {C}

/-- **On a word of read pieces the projected coordinate vectors form a corner family** (`leaf_family`). -/
theorem isCornerFamily_coordFam (hA : A.Laws) (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    IsCornerFamily laws (stateMat U D) (coordFam C U D) := by
  obtain ⟨h₁, h₂⟩ := leaf_family hA hAL U hU cls hcls D hD
  refine ⟨fun j => h₁ _, fun X hX => ?_⟩
  have hr : Set.range (coordFam C U D) = Set.range fun p =>
      stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1) :=
    (Fintype.equivFin (R.Reg × WordIdx R.letterDim (U.map V.base))).symm.surjective.range_comp fun p =>
      stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1)
  rw [hr]
  exact h₂ X hX

variable (C) (Cl)

/-- The class map of the empty word. -/
def nilCls : Fin ([] : List (Fin V.pieces)).length → Cl := fun i => i.elim0

/-- **The corner of the empty word** at the member. -/
def nilCorner : C.NMor [] [] :=
  Classical.choose (cornerFacts (C := C) [] Cl (nilCls Cl) (fun i => i.elim0) C.liveWord_nil)

/-- The coordinates of the empty corner are those of the class average on the empty word. -/
theorem nilCorner_ω : (nilCorner C Cl).ω = opCoords [] (V.classAverageOp [] (nilCls Cl)) :=
  Classical.choose_spec (cornerFacts (C := C) [] Cl (nilCls Cl) (fun i => i.elim0) C.liveWord_nil)

variable {Cl}

/-- **The member of the empty word** with the transposition variant `b`. -/
def nilMember (gens : List (C.ColouredGen Cl letterOf)) (b : Cl → Bool) : R.OMap (A.nw []) (A.nw []) :=
  ((canonicalPlacement C [] (nilCls Cl) gens ((fun _ => 0), b)).map
    fun m => (cornerCut (nilCorner C Cl) m).1).getD 0

/-- **The tables of the members of the empty word.** -/
def nilTabs (gens : List (C.ColouredGen Cl letterOf)) (bs : List (Cl → Bool)) : List (Tab L.K × ℕ) :=
  bs.map fun b => (semTab R (coordFam C [] (nilCorner C Cl))
    [atUnit (R.regAlgebra laws) (A.act [] (nilMember C gens b)), 1], 1)

variable (Cl)

/-- **The vector block of the empty word.** -/
def nilVBlk : List (List (List L.K)) := vBlk R (coordFam C [] (nilCorner C Cl)) (ambVec laws [] [])

variable {C} {Cl}

/-- **The entries at the empty word** (Section 15): the tables of the members at the empty word, in a corner family
of the empty word, for every list of labels. -/
theorem entries_nil (hA : A.Laws) (hAL : C.ActionLaws) (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) (sx sy : WordIdx V.spin []) (D : C.NMor [] [])
    (hD : D.ω = opCoords [] (V.classAverageOp [] (V.colourOf [] sx sy))) (labs : List (List (ℕ × ℕ))) :
    ∃ (ks : Fin ((cutMembers C gens bs [] (V.colourOf [] sx sy) D).map
          fun m => atUnit (R.regAlgebra laws) (A.act [] m)).length → ℕ)
      (gs : ∀ j, Fin (ks j) → Matrix (R.Reg × WordIdx R.letterDim (([] : List (Fin V.pieces)).map V.base))
        (R.Reg × Unit) L.K),
      (∀ j, IsCornerFamily laws (stateMat [] D) (gs j)) ∧
      (nilTabs C gens bs).map (fun e => (e, labs.map fun _ => nilVBlk C V.Colour)) =
        List.ofFn fun j => ((semTab R (gs j) [((cutMembers C gens bs [] (V.colourOf [] sx sy) D).map
            fun m => atUnit (R.regAlgebra laws) (A.act [] m)).get j, 1], 1),
          vTab R (gs j) (labs.map (ambVec laws (([] : List (Fin V.pieces)).map V.base)))) := by
  have hcls : V.colourOf [] sx sy = nilCls V.Colour := funext fun i => i.elim0
  have hDD : D = nilCorner C V.Colour :=
    NMor.ω_injective (hD.trans (by rw [hcls]; exact (nilCorner_ω C V.Colour).symm))
  subst hDD
  rw [hcls]
  have hrun : (nilTabs C gens bs).map (fun e => (e, labs.map fun _ => nilVBlk C V.Colour)) =
      (familyIndex gens.length ([] : List (Fin V.pieces)).length bs).map fun nb =>
        ((semTab R (coordFam C [] (nilCorner C V.Colour))
          [atUnit (R.regAlgebra laws) (A.act [] (nilMember C gens nb.2)), 1], 1),
          labs.map fun _ => nilVBlk C V.Colour) := by
    rw [List.length_nil, familyIndex_bound_zero, List.map_map, nilTabs, List.map_map]
    rfl
  rw [hrun]
  refine VerificationData.exists_tables_ofFn _ _ (fun m => atUnit (R.regAlgebra laws) (A.act [] m)) _ _ _
    fun nb hnb => ⟨_, coordFam C [] (nilCorner C V.Colour),
      isCornerFamily_coordFam hA hAL [] C.liveWord_nil (nilCls V.Colour) (fun i => i.elim0) _
        (nilCorner_ω C V.Colour), ?_⟩
  rw [List.length_nil, familyIndex_bound_zero] at hnb
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hnb
  refine Prod.ext rfl ?_
  simp only [vTab, List.map_map]
  rfl

end EmptyWord

/-! ## Transport along an equality of words -/

section Transport

/-- **The entry of a member is carried along an equality of words**, with the corner and the member. -/
theorem transport_entry {w w' : List (Fin V.pieces)} (h : w = w') {D : C.NMor [] w} {D' : C.NMor [] w'}
    (hD : HEq D D') {y : R.OMap (A.nw []) (A.nw w)} {y' : R.OMap (A.nw []) (A.nw w')} (hy : HEq y y') {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × Unit) L.K)
    (hf : IsCornerFamily laws (stateMat w D) f) (labs : List (List (ℕ × ℕ))) :
    ∃ f' : Fin k → Matrix (R.Reg × WordIdx R.letterDim (w'.map V.base)) (R.Reg × Unit) L.K,
      IsCornerFamily laws (stateMat w' D') f' ∧
      semTab R f [atUnit (R.regAlgebra laws) (A.act w y), 1] =
        semTab R f' [atUnit (R.regAlgebra laws) (A.act w' y'), 1] ∧
      vTab R f (labs.map (ambVec laws (w.map V.base))) = vTab R f' (labs.map (ambVec laws (w'.map V.base))) := by
  subst h
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hy
  exact ⟨f, hf, rfl, rfl⟩

/-- **Two corners of equal words with equal class maps are equal.** -/
theorem corner_heq_of_cls {Cl : Type} [DecidableEq Cl] {w w' : List (Fin V.pieces)} (h : w = w')
    (cls : Fin w.length → Cl) (cls' : Fin w'.length → Cl)
    (hcls : ∀ (i : Fin w.length) (j : Fin w'.length), i.val = j.val → cls i = cls' j)
    {D : C.NMor [] w} (hD : D.ω = opCoords w (V.classAverageOp w cls)) {D' : C.NMor [] w'}
    (hD' : D'.ω = opCoords w' (V.classAverageOp w' cls')) : HEq D D' := by
  subst h
  have hc : cls = cls' := funext fun i => hcls i i rfl
  subst hc
  exact heq_of_eq (NMor.ω_injective (hD.trans hD'.symm))

/-- The cut members of equal corners and members. -/
theorem cornerCut_heq {w w' : List (Fin V.pieces)} (h : w = w') {D m : C.NMor [] w} {D' m' : C.NMor [] w'}
    (hD : HEq D D') (hm : HEq m m') : HEq (cornerCut D m).1 (cornerCut D' m').1 := by
  subst h
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hm
  rfl

end Transport

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
