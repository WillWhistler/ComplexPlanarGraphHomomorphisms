module

public import SymPlGH.Decision.Loops.Cut.OddBounds
public import SymPlGH.Decision.Loops.Cut.SumLetters

/-!
# The extended grading letters at a sum of simple units and the chain rows of their parts (Section 44)

Theorem 44.4 (bounded objects for the string calculation) with Section 44 (the new input letters `Z` at `o`
are `L(X) = D'_i X D_j` for a cut letter `X` or a unit path, so have length at most `2k + 1`; the cyclic
factors, the generator loops and the normal strings; the graded test over the resulting sum of
corners), in the symmetric ranges of the natural category of the sum of a separated family of simple units.

* `CutSetting.inCorner`: the corner object of an input letter, the unit for the empty path;
* `exists_loopPaths`: the cut paths of the grading letters (`LoopLetterFacts.loopLetter` at the edge words of the
generator loops);
* `flatIdx`: the letters of the concatenated factors of the corners are the letters of the corners;
* `ELo`, `normal_ELo`, `exists_ELo_derivation`: the edge word of a string at one corner; its normal vector is the
  exponent vector of the letters of the corner, so two strings with the same exponents at the corner give a word with a
  derivation of bounded length;
* `chainRow_prod`, `chainRow_prodInput`: products of the corner objects of the letters of two strings, the corner
  objects of letters of other corners being the unit, are chain rows when the cut path of the concatenation has
  bounded chain length;
* `sumΦ`, `gradeS`: the factors of the sum, the cyclic factors of the corners concatenated; the grade of the sum at
  a corner, the grade of the corner at its letters and zero elsewhere, with the length of its normal string;
* `bndC`, `famL`, `sL`, `pairL`, `partsL`: each grading letter of the sum is the strand of its cut path in its
  corner, extended by the unit in the other corners and in the complement of the sum (`extPair`), so that its cup has
  Gram `λ`, with its parts at the corners;
* `chainRow_wrapL`, `chainRow_ruleL`, `chainRow_inputL`: the parts of the wraps, of the objects `u v̄` of the rules
  and of the objects `Z v̄` of the input letters at the corners are chain rows;
* `card_sL_le`: an extended grading letter is realized with at most the size of its cut path plus the reference.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Tensor.Symmetry
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

/-! ### Input letters and sizes of strands -/

section Generic

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}

namespace CutSetting

variable {g : LoopGraph} (S : CutSetting g d')

/-- **The corner object of an input letter** (Section 44: the new input letters `Z` at `o` are `L(X) = D'_i X D_j`
for a cut letter `X` or a unit path): the cut path of a token word from `o_a` to itself, the unit for the empty
path. -/
def inCorner (a : Fin S.m) [Fact (UnitProj d' (S.o a))] :
    (X : List (Tok S.m S.Γ)) → S.FitsFrom a a X → Corner d' (S.o a)
  | [], _ => 𝟙_ _
  | t :: X, h => S.pathCorner a (t :: X) h (List.cons_ne_nil _ _)

/-- The corner object of an input letter embeds isometrically in its cut path. -/
theorem exists_iso_inCorner (a : Fin S.m) [Fact (UnitProj d' (S.o a))] :
    ∀ (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X), ∃ e : (S.inCorner a X hX).obj ⟶ S.path X,
      IsIsometry (DaggerKaroubi.monoidalDagger d') e
  | [], _ => ⟨unitι (S.o a), unitι_iso (d := d') (o := S.o a)⟩
  | _ :: _, _ => ⟨𝟙 _, isIso_id _⟩

end CutSetting

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fk : RefFrobenius K} (Gb : BimFunctor d' Fk)
  {κ Λ : Type} {R : κ → C'} {D : Λ → C'} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d') G} {Ds kr : ℕ}

/-- **The realized size of the strand of a string** (Theorem 44.4: a path of length at most `b` has dimension at most
`p^{b+1}`, by products). -/
theorem card_strandV_le (hs : ∀ x, Fintype.card (Gb.obj (ltr x).g.s).bim.ι ≤ Ds) (hk : Fk.k ≤ kr) :
    ∀ u : List (GLetter Φ.n), Fintype.card (Gb.obj (strS ltr u).V).bim.ι ≤ max 1 Ds ^ u.length * kr
  | [] => by
    show Fintype.card (Gb.obj (𝟙_ C')).bim.ι ≤ _
    rw [card_unit_obj_eq Gb]
    simpa using hk
  | x :: u => by
    have ih := card_strandV_le hs hk u
    show Fintype.card (Gb.obj ((ltr x).g.s ⊗ (strS ltr u).V)).bim.ι ≤ _
    refine (card_tensor_obj_le Gb _ _).trans ?_
    calc _ ≤ max 1 Ds * (max 1 Ds ^ u.length * kr) := Nat.mul_le_mul ((hs x).trans (le_max_right _ _)) ih
      _ = max 1 Ds ^ (x :: u).length * kr := by rw [List.length_cons, pow_succ]; ring

/-- The realized size of the conjugate strand of a string. -/
theorem card_strandVb_le (hsb : ∀ x, Fintype.card (Gb.obj (ltr x).g.sb).bim.ι ≤ Ds) (hk : Fk.k ≤ kr) :
    ∀ u : List (GLetter Φ.n), Fintype.card (Gb.obj (strS ltr u).Vb).bim.ι ≤ max 1 Ds ^ u.length * kr
  | [] => by
    show Fintype.card (Gb.obj (𝟙_ C')).bim.ι ≤ _
    rw [card_unit_obj_eq Gb]
    simpa using hk
  | x :: u => by
    have ih := card_strandVb_le hsb hk u
    show Fintype.card (Gb.obj ((strS ltr u).Vb ⊗ (ltr x).g.sb)).bim.ι ≤ _
    refine (card_tensor_obj_le Gb _ _).trans ?_
    calc _ ≤ (max 1 Ds ^ u.length * kr) * max 1 Ds := Nat.mul_le_mul ih ((hsb x).trans (le_max_right _ _))
      _ = max 1 Ds ^ (x :: u).length * kr := by rw [List.length_cons, pow_succ]; ring

end Generic

/-! ### Chain lengths at a simple unit of the odd data -/

section Odd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))

/-- **A cut path whose edge string has a derivation of bounded length has chain length at most `cutBound`** (the neutral
bound with the derivation
length of the count map). -/
theorem CL_of_derivation {Y : List (Tok m Od.Γ)} {s t : Fin g.nv} {M : ℕ}
    (hM : g.StepIn s t M (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab Y) [])
    (hMb : M ≤ LoopGraph.Nbound k ℓ
      (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab Y).length) {L : ℕ}
    (hL : Y.length ≤ L) :
    (F.chainLengths sums).CL ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path Y)
      (cutBound k ℓ L) := by
  refine (ChainLengths.neutral (C := F.chainLengths sums) M Y hM).mono ?_
  have he := (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).length_edgeStr_le Y
  have h1 := Nat.mul_le_mul_right (ℓ + 2 * k) (hMb.trans (LoopGraph.Nbound_mono (he.trans hL)))
  unfold cutBound
  exact Nat.add_le_add hL h1

/-- **The cut paths of the grading letters** (Section 44, loop letters: for a positive or negative grading
letter `s` a path at `o` realizing the edge word of that letter is taken), of length at most
`loopLen k ℓ` when the generator loops have length at most `genBound k ℓ`. -/
theorem exists_loopPaths (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    {n : ℕ} (gens : List (List g.Letter)) (hgen : ∀ v ∈ gens, v.length ≤ LoopGraph.genBound k ℓ)
    (hw : ∀ x : Fin n × Bool, LoopGraph.ewL gens x ≠ [] ∧ g.Path (cls a) (cls a) (LoopGraph.ewL gens x)) :
    ∃ Xp : Fin n × Bool → List (Tok m Od.Γ),
      (∀ x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a (Xp x)) ∧
      (∀ x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp x) =
        LoopGraph.ewL gens x) ∧
      (∀ x, (Xp x).length ≤ loopLen k ℓ) ∧
      ∀ x, Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a (Xp x)) := by
  have h : ∀ x : Fin n × Bool, ∃ X : List (Tok m Od.Γ),
      (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a X ∧
      edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X = LoopGraph.ewL gens x ∧
      X.length ≤ loopLen k ℓ ∧
      Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a X) := by
    intro x
    obtain ⟨X, hX, hXe, hXl, hPc⟩ := LL.loopLetter a (LoopGraph.ewL gens x) (hw x).1 (hw x).2
    refine ⟨X, hX, hXe, hXl.trans ?_, hPc⟩
    have h1 := LoopGraph.length_ewL_le hgen x
    have h2 := Nat.mul_le_mul_right (k - 1) (Nat.add_le_add_right h1 1)
    unfold loopLen
    omega
  choose Xp h1 h2 h3 h4 using h
  exact ⟨Xp, h1, h2, h3, h4⟩

end Odd

/-! ### The letters of concatenated factors -/

section Index

/-- In a flat map over `finRange N`, the entries of block `j` start after the earlier blocks. -/
theorem getElem?_flatMap_finRange {α : Type*} : ∀ {N : ℕ} (F : Fin N → List α) (j : Fin N) (t : ℕ),
    t < (F j).length →
      ((List.finRange N).flatMap F)[(∑ i : Fin j, (F (Fin.castLE j.2.le i)).length) + t]? = (F j)[t]?
  | 0, _, j, _, _ => j.elim0
  | N + 1, F, j, t, ht => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    induction j using Fin.cases with
    | zero =>
      rw [show ∑ i : Fin ((0 : Fin (N + 1)) : ℕ), (F (Fin.castLE (Fin.is_lt 0).le i)).length = 0 from
        Finset.sum_eq_zero fun i _ => Fin.elim0 i, zero_add]
      exact List.getElem?_append_left ht
    | succ j =>
      have e : ∑ i : Fin (j.succ : ℕ), (F (Fin.castLE (j.succ).2.le i)).length =
          (F 0).length + ∑ i : Fin j, ((F ∘ Fin.succ) (Fin.castLE j.2.le i)).length := by
        change ∑ i : Fin ((j : ℕ) + 1), (F (Fin.castLE (j.succ).2.le i)).length = _
        rw [Fin.sum_univ_succ]
        congr 1
      rw [e, add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact getElem?_flatMap_finRange (F ∘ Fin.succ) j t ht

/-- The length of a flat map over `finRange N` is the sum of the lengths. -/
theorem length_flatMap_finRange {α : Type*} {N : ℕ} (F : Fin N → List α) :
    ((List.finRange N).flatMap F).length = ∑ j, (F j).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]

/-- **The letters of the concatenation of lists indexed by `Fin N`** are the letters of the lists. -/
def flatIdx {α : Type*} {N : ℕ} (F : Fin N → List α) :
    Fin ((List.finRange N).flatMap F).length ≃ Σ j, Fin (F j).length :=
  (finCongr (length_flatMap_finRange F)).trans finSigmaFinEquiv.symm

/-- Reading a flat map at an index is reading its block at the local index. -/
theorem flatIdx_get {α : Type*} {N : ℕ} (F : Fin N → List α) (i : Fin ((List.finRange N).flatMap F).length) :
    ((List.finRange N).flatMap F).get i = (F (flatIdx F i).1).get (flatIdx F i).2 := by
  set k := flatIdx F i with hk
  have hi : (i : ℕ) = ∑ i : Fin k.1, (F (Fin.castLE k.1.2.le i)).length + k.2 := by
    have := finSigmaFinEquiv_apply (n := fun j => (F j).length) k
    rw [← this, hk]
    simp [flatIdx]
  have h := getElem?_flatMap_finRange F k.1 k.2 k.2.2
  rw [← hi] at h
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans (h.trans (List.getElem?_eq_getElem _)))

end Index

/-! ### The edge words of strings at one corner -/

section Grades

variable {g : LoopGraph} {b : Fin g.nv} {k ℓ : ℕ} {fac : List ℕ} {gens : List (List g.Letter)}
  {normal : List g.Letter → Fin fac.length → ℤ}
  (hgenP : ∀ v ∈ gens, g.Path b b v)
  (hadd : ∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
    (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0)
  (htriv : ∀ w w', g.Path b b w → g.Path b b w' →
    ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') []))
  (hsingle : ∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1)
  {ι' : Type}

variable (gens) in
/-- **The edge word of a string at one corner**: the edge words of the letters of the corner, the other letters
dropped. -/
def ELo {n : ℕ} (lk : ι' → Option (Fin n × Bool)) (w : List ι') : List g.Letter :=
  w.flatMap fun x => (lk x).elim [] (LoopGraph.ewL gens)

include hgenP in
/-- The expanded word of every letter word is a loop at the base. -/
theorem path_ELo {n : ℕ} (lk : ι' → Option (Fin n × Bool)) : ∀ w : List ι', g.Path b b (ELo gens lk w)
  | [] => rfl
  | x :: w => by
    change g.Path b b ((lk x).elim [] (LoopGraph.ewL gens) ++ ELo gens lk w)
    refine LoopGraph.Path.append ?_ (path_ELo lk w)
    cases lk x with
    | none => rfl
    | some t => exact LoopGraph.path_ewL hgenP t

/-- The exponent of a string at a factor of one corner. -/
def expoLo (hne : ∀ f ∈ fac, f ≠ 1) (lk : ι' → Option (GLetter (LoopGraph.loopΦ fac hne).n)) (w : List ι')
    (j : Fin fac.length) : ℤ :=
  (w.map fun x => (lk x).elim 0 fun t => if t.1 = j then (LoopGraph.loopΦ fac hne).sgn t else 0).sum

include hgenP hadd htriv hsingle in
/-- **The normal vector of the edge word of a string at one corner is its exponent vector at the corner.** -/
theorem normal_ELo (hne : ∀ f ∈ fac, f ≠ 1) (lk : ι' → Option (GLetter (LoopGraph.loopΦ fac hne).n)) :
    ∀ (w : List ι') (j : Fin fac.length), normal (ELo gens lk w) j ≡ expoLo hne lk w j [ZMOD (fac.get j : ℤ)]
  | [], j => by
    change normal [] j % _ = (0 : ℤ) % _
    rw [LoopGraph.normal_nil hadd j, Int.zero_emod]
  | x :: w, j => by
    have hp : g.Path b b ((lk x).elim [] (LoopGraph.ewL gens)) := by
      cases lk x with
      | none => rfl
      | some t => exact LoopGraph.path_ewL hgenP t
    have h1 := LoopGraph.normal_append hadd hp (path_ELo hgenP lk w) j
    have h2 := normal_ELo hne lk w j
    have h3 : normal ((lk x).elim [] (LoopGraph.ewL gens)) j ≡
        (lk x).elim 0 (fun t => if t.1 = j then (LoopGraph.loopΦ fac hne).sgn t else 0) [ZMOD (fac.get j : ℤ)] := by
      cases lk x with
      | none =>
        change normal [] j % _ = (0 : ℤ) % _
        rw [LoopGraph.normal_nil hadd j, Int.zero_emod]
      | some t => exact LoopGraph.normal_ewL hgenP hadd htriv hsingle hne t j
    exact h1.trans (h3.add h2)

include hgenP hadd htriv hsingle in
/-- **Two strings with the same exponents at a corner give a word with a derivation of bounded length** (Section 44). -/
theorem exists_ELo_derivation (hne : ∀ f ∈ fac, f ≠ 1)
    (hbound : ∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
      ∃ M ≤ LoopGraph.Nbound k ℓ w.length, g.StepIn b b M w [])
    (lk : ι' → Option (GLetter (LoopGraph.loopΦ fac hne).n)) (u v : List ι')
    (hexp : ∀ j, expoLo hne lk u j ≡ expoLo hne lk v j [ZMOD (fac.get j : ℤ)]) :
    ∃ M ≤ LoopGraph.Nbound k ℓ (ELo gens lk u ++ g.inv (ELo gens lk v)).length,
      g.StepIn b b M (ELo gens lk u ++ g.inv (ELo gens lk v)) [] := by
  refine hbound _ (LoopGraph.Path.append (path_ELo hgenP lk u) (LoopGraph.Path.inv (path_ELo hgenP lk v))) ?_
  intro j
  have h1 := LoopGraph.normal_append hadd (path_ELo hgenP lk u) (LoopGraph.Path.inv (path_ELo hgenP lk v)) j
  have h2 := LoopGraph.normal_inv hadd htriv (path_ELo hgenP (b := b) lk v) j
  have h3 := normal_ELo hgenP hadd htriv hsingle hne lk u j
  have h4 := normal_ELo hgenP hadd htriv hsingle hne lk v j
  have h6 := h1.trans ((h3.trans (hexp j)).add (h2.trans h4.neg))
  have e : expoLo hne lk v j + -expoLo hne lk v j = 0 := by ring
  rw [e] at h6
  have h7 : _ % (fac.get j : ℤ) = 0 % (fac.get j : ℤ) := h6
  rwa [Int.zero_emod] at h7

/-- A spanning tree carried along an equality of base vertices has the same counts and the same lattice. -/
theorem spanTree_cast {g : LoopGraph} {b b' : Fin g.nv} (h : b = b') (T : LoopGraph.SpanTree g b) :
    (cast (congrArg (LoopGraph.SpanTree g) h) T).cnt = T.cnt ∧
      (cast (congrArg (LoopGraph.SpanTree g) h) T).InL = T.InL := by
  subst h
  exact ⟨rfl, rfl⟩

end Grades

/-! ### Products of the corner objects of the letters of strings -/

section Products

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} {a : Fin m} [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  {ι' : Type} {Xk : ι' → List (Tok m Od.Γ)} {Pk Pbk : ι' → Corner (naturalDagger Od.Xs) (oN a)}

/-- **The product of the corner objects of the letters of a string embeds in the cut path of the concatenation**,
when the corner object of each letter embeds isometrically in the cut path of the letter. -/
theorem exists_iso_listObj_path'
    (ek : ∀ x, ∃ e : (Pk x).obj ⟶ (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (Xk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e) :
    ∀ w : List ι', ∃ e : (listObj Pk w).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (w.flatMap Xk),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e
  | [] => ⟨unitι (oN a), unitι_iso (d := naturalDagger Od.Xs) (o := oN a)⟩
  | x :: w => by
    obtain ⟨e1, he1⟩ := ek x
    obtain ⟨e, he⟩ := exists_iso_listObj_path' ek w
    refine ⟨(e1 ⊗ₘ e) ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint
      (listObjAppend (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).obj (Xk x) (w.flatMap Xk)), ?_⟩
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight he1 _).comp (IsIsometry.whiskerLeft _ he)).comp
      (listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) _ _ _)

/-- **The reversed product of the conjugate corner objects embeds in the cut path of the reversed dual.** -/
theorem exists_iso_rev_path'
    (ebk : ∀ x, ∃ e : (Pbk x).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (dualW Tok.dual (Xk x)),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e) :
    ∀ v : List ι', ∃ e : (cornerRev Od a Pbk v).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (dualW Tok.dual (v.flatMap Xk)),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e
  | [] => ⟨unitι (oN a), unitι_iso (d := naturalDagger Od.Xs) (o := oN a)⟩
  | x :: v => by
    obtain ⟨e1, he1⟩ := ebk x
    obtain ⟨e, he⟩ := exists_iso_rev_path' ebk v
    have hd : dualW Tok.dual ((x :: v).flatMap Xk) = dualW Tok.dual (v.flatMap Xk) ++ dualW Tok.dual (Xk x) := by
      rw [List.flatMap_cons, dualW_append]
    refine ⟨(e ⊗ₘ e1) ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint
        (listObjAppend (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).obj
          (dualW Tok.dual (v.flatMap Xk)) (dualW Tok.dual (Xk x))) ≫ eqToHom (congrArg _ hd.symm), ?_⟩
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight he _).comp (IsIsometry.whiskerLeft _ he1)).comp
      ((listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) _ _ _).comp
        (isIsometry_eqToHom _))

variable {A Ab : ι' → TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))}

/-- **The product along a string embeds in the corner object of the product of the corner objects.** -/
theorem exists_iso_rprodL
    (hA : ∀ x, ∃ f : A x ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) f) :
    ∀ w : List ι', ∃ e : rprodL A w ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (listObj Pk w),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) e
  | [] => ⟨𝟙 _, isIso_id _⟩
  | x :: w => by
    obtain ⟨f, hf⟩ := hA x
    obtain ⟨e, he⟩ := exists_iso_rprodL hA w
    refine ⟨(f ⊗ₘ e) ≫ inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pk x)
      (listObj Pk w), ?_⟩
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight hf _).comp (IsIsometry.whiskerLeft _ he)).comp
      (IsIsometry.of_unitary (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) _ _))

/-- **The reversed product along a string embeds in the corner object of the reversed product.** -/
theorem exists_iso_lprodL
    (hAb : ∀ x, ∃ f : Ab x ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pbk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) f) :
    ∀ v : List ι', ∃ e : lprodL Ab v ⟶
        incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (cornerRev Od a Pbk v),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) e
  | [] => ⟨𝟙 _, isIso_id _⟩
  | x :: v => by
    obtain ⟨f, hf⟩ := hAb x
    obtain ⟨e, he⟩ := exists_iso_lprodL hAb v
    refine ⟨(e ⊗ₘ f) ≫ inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
      (cornerRev Od a Pbk v) (Pbk x), ?_⟩
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight he _).comp (IsIsometry.whiskerLeft _ hf)).comp
      (IsIsometry.of_unitary (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) _ _))

/-- A chain row moves back along an isometry. -/
theorem ChainRow.of_isometry {A' B : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))} {b : ℕ}
    {e : A' ⟶ B}
    (he : IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) e)
    (h : ChainRow Od a B b) : ChainRow Od a A' b := by
  obtain ⟨ws, hws, hR⟩ := h
  exact ⟨ws, hws, RowIso.comp he hR⟩

variable (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))

include F sums in
/-- **The product along one string followed by the reversed product along another is a chain row** when the cut
path of the concatenation of the paths of the first and the reversed dual paths of the second has bounded chain
length (Section 44). -/
theorem chainRow_prod
    (hA : ∀ x, ∃ f : A x ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) f)
    (hAb : ∀ x, ∃ f : Ab x ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pbk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) f)
    (ek : ∀ x, ∃ e : (Pk x).obj ⟶ (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (Xk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e)
    (ebk : ∀ x, ∃ e : (Pbk x).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (dualW Tok.dual (Xk x)),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e)
    (u v : List ι') {b : ℕ}
    (hCL : (F.chainLengths sums).CL ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path
      (u.flatMap Xk ++ dualW Tok.dual (v.flatMap Xk))) b) :
    ChainRow Od a (rprodL A u ⊗ lprodL Ab v) b := by
  obtain ⟨e1, he1⟩ := exists_iso_listObj_path' ek u
  obtain ⟨e2, he2⟩ := exists_iso_rev_path' ebk v
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U
  have hQ : (F.chainLengths sums).CL (listObj Pk u ⊗ cornerRev Od a Pbk v).obj b := by
    refine CL_of_isometry Od F sums (e := (e1 ⊗ₘ e2) ≫
      (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint
        (listObjAppend S.obj (u.flatMap Xk) (dualW Tok.dual (v.flatMap Xk)))) ?_ hCL
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight he1 _).comp (IsIsometry.whiskerLeft _ he2)).comp
      (listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) _ _ _)
  obtain ⟨ws, hws, hR⟩ := chainRow_of_CL Od a F sums (listObj Pk u ⊗ cornerRev Od a Pbk v) hQ
  obtain ⟨f1, hf1⟩ := exists_iso_rprodL hA u
  obtain ⟨f2, hf2⟩ := exists_iso_lprodL hAb v
  refine ⟨ws, hws, RowIso.comp (e := (f1 ⊗ₘ f2) ≫
    inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) _ _) ?_ hR⟩
  rw [MonoidalCategory.tensorHom_def]
  exact ((IsIsometry.whiskerRight hf1 _).comp (IsIsometry.whiskerLeft _ hf2)).comp
    (IsIsometry.of_unitary (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) _ _))

include F sums in
/-- **An input object followed by the reversed product along a string is a chain row** when the input object embeds
isometrically in a cut path `X₀` and the cut path `X₀` followed by the reversed dual paths of the string has bounded
chain length (Section 44). -/
theorem chainRow_prodInput
    (hAb : ∀ x, ∃ f : Ab x ⟶ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (Pbk x),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) f)
    (ebk : ∀ x, ∃ e : (Pbk x).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (dualW Tok.dual (Xk x)),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e)
    (Q0 : Corner (naturalDagger Od.Xs) (oN a)) {X0 : List (Tok m Od.Γ)}
    (e0 : Q0.obj ⟶ (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path X0)
    (he0 : IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e0) (v : List ι') {b : ℕ}
    (hCL : (F.chainLengths sums).CL ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path
      (X0 ++ dualW Tok.dual (v.flatMap Xk))) b) :
    ChainRow Od a (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) Q0 ⊗ lprodL Ab v) b := by
  obtain ⟨e2, he2⟩ := exists_iso_rev_path' ebk v
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U
  have hQ : (F.chainLengths sums).CL (Q0 ⊗ cornerRev Od a Pbk v).obj b := by
    refine CL_of_isometry Od F sums (e := (e0 ⊗ₘ e2) ≫
      (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint
        (listObjAppend S.obj X0 (dualW Tok.dual (v.flatMap Xk)))) ?_ hCL
    rw [MonoidalCategory.tensorHom_def]
    exact ((IsIsometry.whiskerRight he0 _).comp (IsIsometry.whiskerLeft _ he2)).comp
      (listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) _ _ _)
  obtain ⟨ws, hws, hR⟩ := chainRow_of_CL Od a F sums (Q0 ⊗ cornerRev Od a Pbk v) hQ
  obtain ⟨f2, hf2⟩ := exists_iso_lprodL hAb v
  refine ⟨ws, hws, RowIso.comp (e := _ ◁ f2 ≫
    inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) Q0 (cornerRev Od a Pbk v)) ?_ hR⟩
  exact (IsIsometry.whiskerLeft _ hf2).comp
    (IsIsometry.of_unitary (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) _ _))

end Products

/-! ### Normal strings of supported vectors -/

/-- **The length of the normal string of a vector supported on a set of factors**: at most `|c_i| + ord_i` letters
per factor of the set. -/
theorem length_normStr_le_of_supp {Φ : Factors} (c : Fin Φ.n → ℤ) (s : Finset (Fin Φ.n))
    (hs : ∀ i ∉ s, c i = 0) {B fb : ℕ} (hc : ∀ i, |c i| ≤ (B : ℤ)) (hfb : ∀ i, Φ.ord i ≤ fb) :
    (normStr Φ c).length ≤ s.card * (B + fb) := by
  classical
  unfold normStr
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ i, (if Φ.ord i = 0 then
      (if 0 ≤ c i then List.replicate (c i).toNat (i, true) else List.replicate (-c i).toNat (i, false))
      else List.replicate (c i % (Φ.ord i : ℤ)).toNat (i, true)).length ≤ if i ∈ s then B + fb else 0 := by
    intro i
    by_cases hi : i ∈ s
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      have h1 := hc i
      have h2 := hfb i
      split_ifs with h0 hci
      · simp only [List.length_replicate]
        have : (c i).toNat ≤ B := by
          have := abs_of_nonneg hci; omega
        omega
      · simp only [List.length_replicate]
        have : (-c i).toNat ≤ B := by
          have := abs_of_neg (lt_of_not_ge hci); omega
        omega
      · simp only [List.length_replicate]
        have hpos : (0 : ℤ) < Φ.ord i := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h3 := Int.emod_lt_of_pos (c i) hpos
        have h4 := Int.emod_nonneg (c i) hpos.ne'
        omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), hs i hi]
      split_ifs <;> simp
  calc _ ≤ ∑ i, (if i ∈ s then B + fb else 0) := Finset.sum_le_sum fun i _ => hterm i
    _ = s.card * (B + fb) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

/-! ### The letters of the sum -/

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)

/-- The concatenated factors of the corners. -/
abbrev sumFall : List ℕ := (List.finRange N).flatMap fac

include hne in
/-- No listed factor of the sum system is `1`. -/
theorem sumFall_ne : ∀ f ∈ sumFall fac, f ≠ 1 := by
  intro f hf
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
  exact hne j f hj

/-- **The factors of the sum**: the cyclic factors of the corners, concatenated. -/
abbrev sumΦ : Factors := LoopGraph.loopΦ (sumFall fac) (sumFall_ne fac hne)

/-- The corner of a letter of the sum. -/
def blkL (x : GLetter (sumΦ fac hne).n) : Fin N := (flatIdx fac x.1).1

/-- The letter of a letter of the sum in its corner. -/
def locL (j : Fin N) (x : GLetter (sumΦ fac hne).n) (h : blkL fac hne x = j) :
    GLetter (LoopGraph.loopΦ (fac j) (hne j)).n :=
  (Fin.cast (congrArg (fun j => (fac j).length) h) (flatIdx fac x.1).2, x.2)

/-- The letter of the sum of a letter of a corner. -/
def globL (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) : GLetter (sumΦ fac hne).n :=
  ((flatIdx fac).symm ⟨j, t.1⟩, t.2)

/-- The flat index of a global letter is its block and local index. -/
theorem flatIdx_globL (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) :
    flatIdx fac (globL fac hne j t).1 = ⟨j, t.1⟩ :=
  Equiv.apply_symm_apply _ _

/-- The block of a global letter is its block. -/
theorem blkL_globL (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) :
    blkL fac hne (globL fac hne j t) = j := by
  rw [blkL, flatIdx_globL]

/-- The local letter of a global letter is the letter. -/
theorem locL_globL (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) :
    locL fac hne j (globL fac hne j t) (blkL_globL fac hne j t) = t := by
  have h := congrArg (fun p : Σ j, Fin (fac j).length => (p.2 : ℕ)) (flatIdx_globL fac hne j t)
  refine Prod.ext (Fin.ext ?_) rfl
  exact h

/-- The global letter of a local letter is the letter. -/
theorem globL_locL (j : Fin N) (x : GLetter (sumΦ fac hne).n) (h : blkL fac hne x = j) :
    globL fac hne j (locL fac hne j x h) = x := by
  subst h
  refine Prod.ext ?_ rfl
  change (flatIdx fac).symm ⟨blkL fac hne x, Fin.cast rfl (flatIdx fac x.1).2⟩ = x.1
  rw [Equiv.symm_apply_eq]
  rfl

/-- The order of a letter of the sum is the order of its letter in its corner. -/
theorem ord_globL (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) :
    (sumΦ fac hne).ord (globL fac hne j t).1 = (LoopGraph.loopΦ (fac j) (hne j)).ord t.1 := by
  change (sumFall fac).get (globL fac hne j t).1 = (fac j).get t.1
  rw [flatIdx_get, flatIdx_globL]

/-- **A letter of the sum is the letter of a letter of a corner exactly at that letter.** -/
theorem eq_globL_iff (j : Fin N) (x : GLetter (sumΦ fac hne).n) (h : blkL fac hne x = j)
    (t : Fin (LoopGraph.loopΦ (fac j) (hne j)).n) :
    x.1 = (globL fac hne j (t, true)).1 ↔ (locL fac hne j x h).1 = t := by
  constructor
  · intro hx
    refine Fin.ext ?_
    have e : flatIdx fac x.1 = ⟨j, t⟩ := by rw [hx]; exact flatIdx_globL fac hne j (t, true)
    exact congrArg (fun p : Σ j, Fin (fac j).length => (p.2 : ℕ)) e
  · intro ht
    calc x.1 = (globL fac hne j (locL fac hne j x h)).1 := by rw [globL_locL]
      _ = (globL fac hne j (t, true)).1 := by simp only [globL, ht]

/-- A letter of another block differs from every global letter of this block. -/
theorem ne_globL_of_ne (j : Fin N) (x : GLetter (sumΦ fac hne).n) (h : blkL fac hne x ≠ j)
    (t : Fin (LoopGraph.loopΦ (fac j) (hne j)).n) : x.1 ≠ (globL fac hne j (t, true)).1 := by
  intro hx
  apply h
  show (flatIdx fac x.1).1 = j
  rw [hx, flatIdx_globL]

/-- **The grade of the sum at a corner**: the grade of the corner at the letters of the corner, zero at the other
letters of the sum. -/
def gradeS (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ) (v : Fin g.nv × g.Pos → ℤ)
    (i : Fin (sumΦ fac hne).n) : ℤ :=
  if h : blkL fac hne (i, true) = j then gmj v (locL fac hne j (i, true) h).1 else 0

/-- The grade of a global letter is read from the grade map of its factor. -/
theorem gradeS_globL (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (v : Fin g.nv × g.Pos → ℤ) (t : Fin (fac j).length) :
    gradeS fac hne j gmj v (globL fac hne j (t, true)).1 = gmj v t := by
  unfold gradeS
  split_ifs with h
  · exact congrArg (gmj v) (congrArg Prod.fst (locL_globL fac hne j (t, true)))
  · exact absurd (blkL_globL fac hne j (t, true)) h

/-- The grade of a letter outside the block is zero. -/
theorem gradeS_of_ne (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (v : Fin g.nv × g.Pos → ℤ) {i : Fin (sumΦ fac hne).n} (h : blkL fac hne (i, true) ≠ j) :
    gradeS fac hne j gmj v i = 0 := by
  unfold gradeS
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- The order of a letter of the sum at a corner is the order of its letter in the corner. -/
theorem ord_locL (j : Fin N) (i : Fin (sumΦ fac hne).n) (h : blkL fac hne (i, true) = j) :
    (sumΦ fac hne).ord i = (fac j).get (locL fac hne j (i, true) h).1 := by
  have e := ord_globL fac hne j (locL fac hne j (i, true) h)
  rw [globL_locL] at e
  exact e

/-- **The grade of the sum at a corner vanishes modulo the orders** where the grade of the corner does. -/
theorem gradeS_emod (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (v : Fin g.nv × g.Pos → ℤ) (hv : ∀ t, gmj v t % ((fac j).get t : ℤ) = 0) (i : Fin (sumΦ fac hne).n) :
    gradeS fac hne j gmj v i % ((sumΦ fac hne).ord i : ℤ) = 0 := by
  unfold gradeS
  split_ifs with h
  · rw [ord_locL fac hne j i h]
    exact hv _
  · exact Int.zero_emod _

/-- **The grade of the sum at a corner is additive modulo the orders** where the grade of the corner is. -/
theorem gradeS_add (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (hA : ∀ v v' t, (gmj (fun x => v x + v' x) t - (gmj v t + gmj v' t)) % ((fac j).get t : ℤ) = 0)
    (v v' : Fin g.nv × g.Pos → ℤ) (i : Fin (sumΦ fac hne).n) :
    (gradeS fac hne j gmj (fun x => v x + v' x) i - (gradeS fac hne j gmj v i + gradeS fac hne j gmj v' i)) %
      ((sumΦ fac hne).ord i : ℤ) = 0 := by
  unfold gradeS
  split_ifs with h
  · rw [ord_locL fac hne j i h]
    exact hA v v' _
  · simp

/-- The grades are bounded by `B` when the block grades are. -/
theorem abs_gradeS_le (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (v : Fin g.nv × g.Pos → ℤ) {B : ℤ} (hB0 : 0 ≤ B) (hv : ∀ t, |gmj v t| ≤ B) (i : Fin (sumΦ fac hne).n) :
    |gradeS fac hne j gmj v i| ≤ B := by
  unfold gradeS
  split_ifs with h
  · exact hv _
  · rw [abs_zero]
    exact hB0

/-- **The length of the normal string of a grade of the sum at a corner**: at most `|c_t| + ord_t` letters for each
factor `t` of the corner. -/
theorem length_normStr_gradeS (j : Fin N) (gmj : (Fin g.nv × g.Pos → ℤ) → Fin (fac j).length → ℤ)
    (v : Fin g.nv × g.Pos → ℤ) {B fb : ℕ} (hv : ∀ t, |gmj v t| ≤ (B : ℤ))
    (hfb : ∀ i, (sumΦ fac hne).ord i ≤ fb) :
    (normStr (sumΦ fac hne) (gradeS fac hne j gmj v)).length ≤ (fac j).length * (B + fb) := by
  classical
  refine (length_normStr_le_of_supp _ (Finset.univ.filter fun i => blkL fac hne (i, true) = j)
    (fun i hi => gradeS_of_ne fac hne j gmj v fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (abs_gradeS_le fac hne j gmj v (Nat.cast_nonneg _) hv) hfb).trans (Nat.mul_le_mul_right _ ?_)
  calc _ ≤ (Finset.univ.image fun t : Fin (fac j).length => (globL fac hne j (t, true)).1).card := by
        refine Finset.card_le_card fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        exact Finset.mem_image.2 ⟨(locL fac hne j (i, true) hi').1, Finset.mem_univ _,
          congrArg Prod.fst (globL_locL fac hne j (i, true) hi')⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (fac j).length := by rw [Finset.card_univ, Fintype.card_fin]

end Letters


/-! ### The extended grading letters of the sum -/

section Extended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)
  (Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ))
  (hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x))
  (hXp0 : ∀ j x, Xp j x ≠ [])

/-- **The corner object of a letter of the sum at a corner**: its cut path in its own corner, the unit elsewhere. -/
def PkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) : Corner (naturalDagger Od.Xs) (oN (aj c)) :=
  if h : blkL fac hne x = c then
    (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner (aj c) (Xp c (locL fac hne c x h))
      (hXp c _) (hXp0 c _)
  else 𝟙_ _

/-- **The conjugate corner object of a letter of the sum at a corner**: its reversed dual path in its own corner,
the unit elsewhere. -/
def PbkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) : Corner (naturalDagger Od.Xs) (oN (aj c)) :=
  if h : blkL fac hne x = c then
    (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner (aj c)
      (dualW Tok.dual (Xp c (locL fac hne c x h)))
      (CutSetting.fits_dualW (S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) _ (hXp c _))
      ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).dualW_ne_nil (hXp0 c _))
  else 𝟙_ _

/-- The cut path of a letter of the sum at a corner: its cut path in its own corner, empty elsewhere. -/
def XkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) : List (Tok m Od.Γ) :=
  if h : blkL fac hne x = c then Xp c (locL fac hne c x h) else []

/-- The letter of a corner of a letter of the sum, if it belongs to that corner. -/
def lkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) : Option (GLetter (LoopGraph.loopΦ (fac c) (hne c)).n) :=
  if h : blkL fac hne x = c then some (locL fac hne c x h) else none

/-- Every strand object of a letter embeds isometrically in the path of its word. -/
theorem exists_iso_PkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) :
    ∃ e : (PkL fac hne Xp hXp hXp0 c x).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path (XkL fac hne Xp c x),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e := by
  by_cases h : blkL fac hne x = c
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h),
      show XkL fac hne Xp c x = _ from dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨𝟙 _, isIso_id _⟩
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h),
      show XkL fac hne Xp c x = _ from dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨unitι (oN (aj c)), unitι_iso (d := naturalDagger Od.Xs) (o := oN (aj c))⟩

/-- Every barred strand object of a letter embeds isometrically in the path of its dual word. -/
theorem exists_iso_PbkL (c : Fin N) (x : GLetter (sumΦ fac hne).n) :
    ∃ e : (PbkL fac hne Xp hXp hXp0 c x).obj ⟶
        (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).path
          (dualW Tok.dual (XkL fac hne Xp c x)),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e := by
  by_cases h : blkL fac hne x = c
  · rw [show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h),
      show XkL fac hne Xp c x = _ from dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨𝟙 _, isIso_id _⟩
  · rw [show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h),
      show XkL fac hne Xp c x = _ from dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨unitι (oN (aj c)), unitι_iso (d := naturalDagger Od.Xs) (o := oN (aj c))⟩

/-- The word of every letter has length within the loop bound. -/
theorem length_XkL_le {k ℓ : ℕ} (hXl : ∀ j x, (Xp j x).length ≤ loopLen k ℓ) (c : Fin N)
    (x : GLetter (sumΦ fac hne).n) : (XkL fac hne Xp c x).length ≤ loopLen k ℓ := by
  unfold XkL
  split_ifs with h
  · exact hXl c _
  · exact Nat.zero_le _

/-- The edge string of the word of a letter is its edge word, or empty outside its block. -/
theorem edgeStr_XkL {gens : Fin N → List (List g.Letter)}
    (hXe : ∀ j x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp j x) =
      LoopGraph.ewL (gens j) x) (c : Fin N) (x : GLetter (sumΦ fac hne).n) :
    edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (XkL fac hne Xp c x) =
      (lkL fac hne c x).elim [] (LoopGraph.ewL (gens c)) := by
  unfold XkL lkL
  split_ifs with h
  · exact hXe c _
  · rfl

/-- **The exponent of a string at a factor of a corner** is the exponent of the string of the sum at the letter. -/
theorem expoLo_lkL (c : Fin N) (t : Fin (LoopGraph.loopΦ (fac c) (hne c)).n) :
    ∀ u : List (GLetter (sumΦ fac hne).n),
      expoLo (hne c) (lkL fac hne c) u t = (sumΦ fac hne).expo u (globL fac hne c (t, true)).1
  | [] => by
    rw [Factors.expo_nil]
    rfl
  | x :: u => by
    have ih := expoLo_lkL c t u
    unfold expoLo at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, Factors.expo_cons]
    congr 1
    unfold lkL
    by_cases h : blkL fac hne x = c
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      simp only [Option.elim]
      by_cases ht : (locL fac hne c x h).1 = t
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht),
          ite_eq_left_of_eq_true _ _ (eq_true ((eq_globL_iff fac hne c x h t).2 ht))]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
          ite_eq_right_of_eq_false _ _ (eq_false fun hx => ht ((eq_globL_iff fac hne c x h t).1 hx))]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp only [Option.elim]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_globL_of_ne fac hne c x h t))]

end Extended


section ExtendedLetters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)
  (Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ))
  (hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x))
  (hXp0 : ∀ j x, Xp j x ≠ [])
  (Pc : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups (aj j) (Xp j x))

/-- **The strand of a letter of a corner** (for Lemma 15.17): its cut path and reversed dual path with the two cups. -/
abbrev cstrand (j : Fin N) (t : GLetter (LoopGraph.loopΦ (fac j) (hne j)).n) :
    LetterStrand (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj j)))) :=
  (CutSetting.PathCups.strand (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) (Pc j t) (hXp j t)
    (hXp0 j t)).toRanges

/-- The Gram of the cup of a letter of the sum: that of its letter in its corner. -/
def lamL (x : GLetter (sumΦ fac hne).n) : ℝ :=
  (cstrand fac hne Xp hXp hXp0 Pc (blkL fac hne x) (locL fac hne (blkL fac hne x) x rfl)).g.lam

/-- The scale `lamL` of every graded letter is positive. -/
theorem lamL_pos (x : GLetter (sumΦ fac hne).n) : 0 < lamL fac hne Xp hXp hXp0 Pc x :=
  (cstrand fac hne Xp hXp hXp0 Pc _ _).g.lam_pos

/-- **The pair of a letter of the sum at a corner**: the strand of its letter in its own corner, the unit with its
cups scaled to the same Gram in the other corners. -/
def bndC (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    Σ X : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))),
      ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))) X :=
  if h : blkL fac hne x = c then
    ⟨(cstrand fac hne Xp hXp hXp0 Pc c (locL fac hne c x h)).g.s,
      (cstrand fac hne Xp hXp hXp0 Pc c (locL fac hne c x h)).toPair⟩
  else ⟨𝟙_ _, unitPairScaled _ (lamL fac hne Xp hXp hXp0 Pc x) (lamL_pos fac hne Xp hXp hXp0 Pc x)⟩

/-- The cup of the bounded corner letter times its adjoint is its scalar times the identity. -/
theorem bndC_r_gram (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    (bndC fac hne Xp hXp hXp0 Pc x c).2.r ≫ (DaggerKaroubi.monoidalDagger
      (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint (bndC fac hne Xp hXp hXp0 Pc x c).2.r =
        (lamL fac hne Xp hXp hXp0 Pc x : ℂ) • 𝟙 _ := by
  by_cases h : blkL fac hne x = c
  · subst h
    rw [show bndC fac hne Xp hXp hXp0 Pc x (blkL fac hne x) = _ from dite_eq_left_of_eq_true (eq_true rfl)]
    exact (cstrand fac hne Xp hXp hXp0 Pc _ _).toPair_r_gram
  · rw [show bndC fac hne Xp hXp hXp0 Pc x c = _ from dite_eq_right_of_eq_false (eq_false h)]
    exact unitPairScaled_r_gram _ (lamL_pos fac hne Xp hXp hXp0 Pc x)

/-- The strand of the bounded corner letter is the inclusion of its strand object. -/
theorem bndC_fst (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    (bndC fac hne Xp hXp hXp0 Pc x c).1 =
      incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PkL fac hne Xp hXp hXp0 c x) := by
  unfold bndC PkL
  by_cases h : blkL fac hne x = c
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    rfl

/-- The dual strand of the bounded corner letter is the inclusion of its barred strand object. -/
theorem bndC_dual (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    (bndC fac hne Xp hXp hXp0 Pc x c).2.dual =
      incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x) := by
  unfold bndC PbkL
  by_cases h : blkL fac hne x = c
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    rfl

/-- Outside its block the strand of the bounded corner letter is the unit. -/
theorem bndC_fst_ne (x : GLetter (sumΦ fac hne).n) {c : Fin N} (h : blkL fac hne x ≠ c) :
    (bndC fac hne Xp hXp hXp0 Pc x c).1 = 𝟙_ _ := by
  unfold bndC
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Outside its block the dual strand of the bounded corner letter is the unit. -/
theorem bndC_dual_ne (x : GLetter (sumΦ fac hne).n) {c : Fin N} (h : blkL fac hne x ≠ c) :
    (bndC fac hne Xp hXp hXp0 Pc x c).2.dual = 𝟙_ _ := by
  unfold bndC
  rw [dite_eq_right_of_eq_false (eq_false h)]
  rfl

variable (e : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs)) [Fact (UnitProj (naturalDagger Od.Xs) e)]

/-- **The pairs of a letter of the sum at the corners and at the complement of the sum**, all of Gram `λ`: the unit
with scaled cups at the complement. -/
def famL (x : GLetter (sumΦ fac hne).n) :
    FamPairs (naturalDagger Od.Xs) (restFam e (fun j => oN (aj j))) (lamL fac hne Xp hXp hXp0 Pc x) where
  X := Fin.cons (α := fun mm => TargetRanges (Corner.dagger (d := naturalDagger Od.Xs)
    (o := restFam e (fun j => oN (aj j)) mm))) (𝟙_ _) fun c => (bndC fac hne Xp hXp hXp0 Pc x c).1
  P := Fin.cons (α := fun mm => ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs)
      (o := restFam e (fun j => oN (aj j)) mm))) (Fin.cons (α := fun mm => TargetRanges
        (Corner.dagger (d := naturalDagger Od.Xs) (o := restFam e (fun j => oN (aj j)) mm))) (𝟙_ _)
          (fun c => (bndC fac hne Xp hXp hXp0 Pc x c).1) mm))
    (unitPairScaled _ (lamL fac hne Xp hXp hXp0 Pc x) (lamL_pos fac hne Xp hXp hXp0 Pc x))
    fun c => (bndC fac hne Xp hXp hXp0 Pc x c).2
  gram mm := by
    induction mm using Fin.cases with
    | zero => exact unitPairScaled_r_gram _ (lamL_pos fac hne Xp hXp hXp0 Pc x)
    | succ c => exact bndC_r_gram fac hne Xp hXp hXp0 Pc x c

end ExtendedLetters


/-! ### Chain rows of the parts at the corners -/

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {fac : Fin N → List ℕ} {hne : ∀ j, ∀ f ∈ fac j, f ≠ 1}
  {Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ)}
  {hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x)}
  {hXp0 : ∀ j x, Xp j x ≠ []}
  (hXl : ∀ j x, (Xp j x).length ≤ loopLen k ℓ)

include F sums hXl in
/-- **The part of a wrap at a corner is a chain row** (Section 44: `s A s̄` has chain length at most `2 b_s + a`):
the wrap of the part of the alphabet by the cut path of the letter in its own corner, the part itself elsewhere. -/
theorem chainRow_wrapL (x : GLetter (sumΦ fac hne).n) (c : Fin N)
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))} {b : ℕ}
    (hA : ChainRow Od (aj c) A b) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x) ⊗
      (A ⊗ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x)))
      (2 * loopLen k ℓ + b) := by
  by_cases h : blkL fac hne x = c
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h),
      show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h)]
    refine ChainRow.mono Od (aj c) (chainRow_wrap Od (aj c) F sums (hXp c _) (hXp0 c _) hA) ?_
    have := hXl c (locL fac hne c x h)
    omega
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h),
      show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h)]
    refine ChainRow.of_isometry (a := aj c) (e := (λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) ?_
      (ChainRow.mono Od (aj c) hA (by omega))
    show ((λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) ≫ (DaggerKaroubi.monoidalDagger
      (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint ((λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) = 𝟙 _
    rw [(DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_comp,
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_leftUnitor,
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

variable {gens : Fin N → List (List g.Letter)} {normal : ∀ j, List g.Letter → Fin (fac j).length → ℤ}
  (hgenP : ∀ j, ∀ v ∈ gens j, g.Path (cls (aj j)) (cls (aj j)) v)
  (hadd : ∀ j w w', g.Path (cls (aj j)) (cls (aj j)) w → g.Path (cls (aj j)) (cls (aj j)) w' → ∀ i,
    (normal j (w ++ w') i - (normal j w i + normal j w' i)) % ((fac j).get i : ℤ) = 0)
  (htriv : ∀ j w w', g.Path (cls (aj j)) (cls (aj j)) w → g.Path (cls (aj j)) (cls (aj j)) w' →
    ((∀ i, (normal j w i - normal j w' i) % ((fac j).get i : ℤ) = 0) ↔
      ∃ N, g.StepIn (cls (aj j)) (cls (aj j)) N (w ++ g.inv w') []))
  (hsingle : ∀ j (i : Fin (fac j).length), normal j ((gens j).getD i []) = Pi.single i 1)
  (hbound : ∀ j w, g.Path (cls (aj j)) (cls (aj j)) w → (∀ i, normal j w i % ((fac j).get i : ℤ) = 0) →
    ∃ M ≤ LoopGraph.Nbound k ℓ w.length, g.StepIn (cls (aj j)) (cls (aj j)) M w [])
  (hXe : ∀ j x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp j x) =
    LoopGraph.ewL (gens j) x)

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The part of the object `u v̄` of a rule at a corner is a chain row** (Section 44): the strings have the same
exponents at the factors of the corner, so the cut path of the letters of the corner has a derivation. -/
theorem chainRow_ruleL (c : Fin N) (u v : List (GLetter (sumΦ fac hne).n))
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) u t ≡ expoLo (hne c) (lkL fac hne c) v t
      [ZMOD ((fac c).get t : ℤ)])
    (huv : u.length + v.length ≤ 2 * ruleLen k ℓ) :
    ChainRow Od (aj c) (rprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x)) u ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (ruleCL k ℓ) := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  have hE : edgeStr S.lab (u.flatMap (XkL fac hne Xp c) ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))) =
      ELo (gens c) (lkL fac hne c) u ++ g.inv (ELo (gens c) (lkL fac hne c) v) := by
    rw [ChainLengths.edgeStr_append, S.edgeStr_dualW, edgeStr_flatMap, edgeStr_flatMap]
    have hfun : (fun x => edgeStr S.lab (XkL fac hne Xp c x)) =
        fun x => (lkL fac hne c x).elim [] (LoopGraph.ewL (gens c)) :=
      funext fun x => edgeStr_XkL fac hne Xp hXe c x
    rw [hfun]
    rfl
  obtain ⟨M, hMb, hM⟩ := exists_ELo_derivation (hgenP c) (hadd c) (htriv c) (hsingle c) (hne c) (hbound c)
    (lkL fac hne c) u v hexp
  rw [← hE] at hM hMb
  have hlen : (u.flatMap (XkL fac hne Xp c) ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))).length ≤
      2 * ruleLen k ℓ * loopLen k ℓ := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le fac hne Xp hXl c) u
    have h2 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le fac hne Xp hXl c) v
    have h3 := Nat.mul_le_mul_left (loopLen k ℓ) huv
    rw [Nat.mul_add] at h3
    have h4 : loopLen k ℓ * (2 * ruleLen k ℓ) = 2 * ruleLen k ℓ * loopLen k ℓ := Nat.mul_comm _ _
    omega
  exact chainRow_prod F sums (Pk := PkL fac hne Xp hXp hXp0 c) (Pbk := PbkL fac hne Xp hXp hXp0 c)
    (Xk := XkL fac hne Xp c) (fun _ => ⟨𝟙 _, isIso_id _⟩) (fun _ => ⟨𝟙 _, isIso_id _⟩)
    (exists_iso_PkL fac hne Xp hXp hXp0 c) (exists_iso_PbkL fac hne Xp hXp hXp0 c) u v
    (CL_of_derivation Od F sums hM hMb hlen)

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The part of the object `Z v̄` of an input letter at its corner is a chain row** (Section 44: the object
`A_Z = Z v̄` of an input `Z` with normal string `v` of its label): the string has the exponents of the normal
vector of the label of the cut path of `Z` at the factors of the corner. -/
theorem chainRow_inputL (c : Fin N) (X : List (Tok m Od.Γ))
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X)
    (hXl' : X.length ≤ 2 * k + 1) (v : List (GLetter (sumΦ fac hne).n)) (hvl : v.length ≤ inStrLen k ℓ)
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) v t ≡
      normal c (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X) t
        [ZMOD ((fac c).get t : ℤ)]) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX) ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (inCL k ℓ) := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  set wX := edgeStr S.lab X with hwX
  have hpath : g.Path (cls (aj c)) (cls (aj c)) wX := S.vertex X hX
  have hpv := path_ELo (hgenP c) (lkL fac hne c) v
  have hnorm : ∀ j, normal c (wX ++ g.inv (ELo (gens c) (lkL fac hne c) v)) j % ((fac c).get j : ℤ) = 0 := by
    intro j
    have h1 := LoopGraph.normal_append (hadd c) hpath (LoopGraph.Path.inv hpv) j
    have h2 := LoopGraph.normal_inv (hadd c) (htriv c) hpv j
    have h3 := normal_ELo (hgenP c) (hadd c) (htriv c) (hsingle c) (hne c) (lkL fac hne c) v j
    have h6 := h1.trans ((Int.ModEq.refl _).add (h2.trans ((h3.trans (hexp j)).neg)))
    have e : normal c wX j + -normal c wX j = 0 := by ring
    rw [e] at h6
    have h7 : _ % ((fac c).get j : ℤ) = 0 % ((fac c).get j : ℤ) := h6
    rwa [Int.zero_emod] at h7
  obtain ⟨M, hMb, hM⟩ := hbound c _ (LoopGraph.Path.append hpath (LoopGraph.Path.inv hpv)) hnorm
  have he : edgeStr S.lab (X ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))) =
      wX ++ g.inv (ELo (gens c) (lkL fac hne c) v) := by
    have hfun : (fun x => edgeStr S.lab (XkL fac hne Xp c x)) =
        fun x => (lkL fac hne c x).elim [] (LoopGraph.ewL (gens c)) :=
      funext fun x => edgeStr_XkL fac hne Xp hXe c x
    rw [ChainLengths.edgeStr_append, S.edgeStr_dualW, edgeStr_flatMap, hfun]
    rfl
  have hlen : (X ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))).length ≤
      2 * k + 1 + inStrLen k ℓ * loopLen k ℓ := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le fac hne Xp hXl c) v
    have h2 := Nat.mul_le_mul_left (loopLen k ℓ) hvl
    rw [Nat.mul_comm (inStrLen k ℓ)]
    omega
  obtain ⟨e0, he0⟩ := S.exists_iso_inCorner (aj c) X hX
  rw [← he] at hM hMb
  exact chainRow_prodInput F sums (Pbk := PbkL fac hne Xp hXp hXp0 c) (Xk := XkL fac hne Xp c)
    (fun _ => ⟨𝟙 _, isIso_id _⟩) (exists_iso_PbkL fac hne Xp hXp hXp0 c) _ e0 he0 _
    (CL_of_derivation Od F sums hM hMb hlen)

end Rows


/-! ### The extended letters with their parts and sizes -/

section ExtendedParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)
  (Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ))
  (hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x))
  (hXp0 : ∀ j x, Xp j x ≠ [])
  (Pc : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups (aj j) (Xp j x))
  (e : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs)) [Fact (UnitProj (naturalDagger Od.Xs) e)]
  (h : ∀ j (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (aj j)) X →
    SymRange (naturalDagger Od.Xs) e X)
  (horth : ∀ j j', j ≠ j' → oN (aj j) ≫ oN (aj j') = 0) (he : e = ∑ j, oN (aj j))
  (sums : HasOrthSums (naturalDagger Od.Xs))

/-- **The extended grading letter of a letter of the sum** (for Lemma 15.17): the orthogonal sum of the flattened
strand of its letter in its own corner, the flattened units of the other corners and of the complement of the sum. -/
abbrev sL (x : GLetter (sumΦ fac hne).n) : TargetRanges (symDagger (naturalDagger Od.Xs) e) :=
  extObj e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) sums
    (famL fac hne Xp hXp hXp0 Pc e x)

/-- Its conjugate. -/
abbrev sbL (x : GLetter (sumΦ fac hne).n) : TargetRanges (symDagger (naturalDagger Od.Xs) e) :=
  extDual e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) sums
    (famL fac hne Xp hXp hXp0 Pc e x)

/-- Its cups. -/
abbrev pairL (x : GLetter (sumΦ fac hne).n) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e))
      (sL fac hne Xp hXp hXp0 Pc e h sums x) :=
  extPair e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) sums
    (famL fac hne Xp hXp hXp0 Pc e x)

include he in
/-- The pairing map of every graded letter followed by its adjoint is the listed scalar. -/
theorem pairL_r_gram (x : GLetter (sumΦ fac hne).n) :
    (pairL fac hne Xp hXp hXp0 Pc e h sums x).r ≫ (DaggerKaroubi.monoidalDagger
      (symDagger (naturalDagger Od.Xs) e)).adjoint (pairL fac hne Xp hXp hXp0 Pc e h sums x).r =
        (lamL fac hne Xp hXp hXp0 Pc x : ℂ) • 𝟙 _ :=
  extPair_r_gram e _ sums _ (restFam_sum he)

/-- **The parts of an extended grading letter** at the corners: the strand of its letter in its own corner, the unit
elsewhere. -/
def partsL (x : GLetter (sumΦ fac hne).n) : SumParts e h (sL fac hne Xp hXp hXp0 Pc e h sums x) :=
  SumParts.ofFam (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h)
    (restFam_orth horth (fun j => (Fact.out : UnitProj (naturalDagger Od.Xs) (oN (aj j))).idem) he)
    (extDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x))
    (flatAtUnitι e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) 0)
    (flatAtUnitι_iso e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) 0)

/-- The parts of its conjugate. -/
def partsLb (x : GLetter (sumΦ fac hne).n) : SumParts e h (sbL fac hne Xp hXp hXp0 Pc e h sums x) :=
  SumParts.ofFam (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h)
    (restFam_orth horth (fun j => (Fact.out : UnitProj (naturalDagger Od.Xs) (oN (aj j))).idem) he)
    (extDualDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x))
    (flatAtUnitι e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) 0)
    (flatAtUnitι_iso e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) 0)

/-- The parts of the grading letter at `x` are the inclusions of the listed corners. -/
theorem partsL_P (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    (partsL fac hne Xp hXp hXp0 Pc e h horth he sums x).P c =
      incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PkL fac hne Xp hXp hXp0 c x) :=
  bndC_fst fac hne Xp hXp hXp0 Pc x c

/-- The parts of the conjugate grading letter at `x` are the inclusions of the listed corners. -/
theorem partsLb_P (x : GLetter (sumΦ fac hne).n) (c : Fin N) :
    (partsLb fac hne Xp hXp hXp0 Pc e h horth he sums x).P c =
      incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x) :=
  bndC_dual fac hne Xp hXp hXp0 Pc x c

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}

include he horth in
/-- **The realized size of an orthogonal sum of flattened ranges** of the corners and of the complement of the sum
which are units except at one corner: at most the size of that summand plus the size of the reference (the units lie
in the unit, `card_ge_of_orthDecomp`). -/
theorem card_extObj_le (G : BimFunctor (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e)) Fr)
    {X : TargetRanges (symDagger (naturalDagger Od.Xs) e)}
    {Y : ∀ mm, TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := restFam e (fun j => oN (aj j)) mm))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e)) X (N + 1)
      (fun mm => flatSAt e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) mm (Y mm)))
    (hY0 : Y 0 = 𝟙_ _) (j0 : Fin N) (hYc : ∀ c, c ≠ j0 → Y c.succ = 𝟙_ _) :
    Fintype.card (G.obj X).bim.ι ≤
      Fintype.card (G.obj (flatSAt e (restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h) j0.succ
        (Y j0.succ))).bim.ι + Fr.k := by
  classical
  set h' := restFam_absorbs (Fact.out : UnitProj (naturalDagger Od.Xs) e) h
  have hterm : ∀ mm, Fintype.card (G.obj (flatSAt e h' mm (Y mm))).bim.ι ≤
      Fintype.card (G.obj (flatSAt e h' mm (𝟙_ _))).bim.ι +
        if mm = j0.succ then Fintype.card (G.obj (flatSAt e h' j0.succ (Y j0.succ))).bim.ι else 0 := by
    intro mm
    by_cases hm : mm = j0.succ
    · subst hm
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact Nat.le_add_left _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), add_zero]
      have hY : Y mm = 𝟙_ _ := by
        induction mm using Fin.cases with
        | zero => exact hY0
        | succ c => exact hYc c fun hc => hm (congrArg Fin.succ hc)
      rw [hY]
  have h1 := card_le_of_orthDecomp G O
  have h2 := card_ge_of_orthDecomp G (unitFamDecomp e h' (restFam_orth horth
    (fun j => (Fact.out : UnitProj (naturalDagger Od.Xs) (oN (aj j))).idem) he) (restFam_sum he))
  rw [card_unit_obj_eq G] at h2
  calc Fintype.card (G.obj X).bim.ι
      ≤ ∑ mm, Fintype.card (G.obj (flatSAt e h' mm (Y mm))).bim.ι := h1
    _ ≤ ∑ mm, (Fintype.card (G.obj (flatSAt e h' mm (𝟙_ _))).bim.ι +
        if mm = j0.succ then Fintype.card (G.obj (flatSAt e h' j0.succ (Y j0.succ))).bim.ι else 0) :=
      Finset.sum_le_sum fun mm _ => hterm mm
    _ = ∑ mm, Fintype.card (G.obj (flatSAt e h' mm (𝟙_ _))).bim.ι +
        Fintype.card (G.obj (flatSAt e h' j0.succ (Y j0.succ))).bim.ι := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j0.succ,
        ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _))]
    _ ≤ Fr.k + Fintype.card (G.obj (flatSAt e h' j0.succ (Y j0.succ))).bim.ι := Nat.add_le_add_right h2 _
    _ = _ := Nat.add_comm _ _

include he horth in
/-- **The realized sizes of an extended grading letter and of its conjugate**: at most those of the cut path of its
letter in its own corner plus the size of the reference. -/
theorem card_sL_le (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p kr k ℓ : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p)
    (hkr : Fr.k ≤ kr) (hXl : ∀ j x, (Xp j x).length ≤ loopLen k ℓ) (x : GLetter (sumΦ fac hne).n) :
    Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj
        (sL fac hne Xp hXp hXp0 Pc e h sums x)).bim.ι ≤ letDim k ℓ p kr + kr ∧
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj
        (sbL fac hne Xp hXp hXp0 Pc e h sums x)).bim.ι ≤ letDim k ℓ p kr + kr := by
  have hlen : ∀ c, max 1 p ^ (XkL fac hne Xp c x).length ≤ max 1 p ^ loopLen k ℓ := fun c =>
    Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) (length_XkL_le fac hne Xp hXl c x)
  constructor
  · refine (card_extObj_le (e := e) (h := h) (horth := horth) (he := he)
      (G := (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges)
      (O := extDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x)) (hY0 := rfl) (j0 := blkL fac hne x)
      (hYc := fun c hc => bndC_fst_ne fac hne Xp hXp hXp0 Pc x (Ne.symm hc))).trans (Nat.add_le_add ?_ hkr)
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card (Gn.ranges.obj (bndC fac hne Xp hXp hXp0 Pc x (blkL fac hne x)).1.obj.X.obj).bim.ι ≤
      letDim k ℓ p kr
    rw [bndC_fst]
    obtain ⟨e', he'⟩ := exists_iso_PkL fac hne Xp hXp hXp0 (blkL fac hne x) x
    refine (card_le_of_isometry Gn.ranges e' he').trans ((card_path_le Gn _ hpt hkr _).trans ?_)
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_right 1 p) _).trans (hlen _))
  · refine (card_extObj_le (e := e) (h := h) (horth := horth) (he := he)
      (G := (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges)
      (O := extDualDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x)) (hY0 := rfl) (j0 := blkL fac hne x)
      (hYc := fun c hc => bndC_dual_ne fac hne Xp hXp hXp0 Pc x (Ne.symm hc))).trans (Nat.add_le_add ?_ hkr)
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card (Gn.ranges.obj (bndC fac hne Xp hXp hXp0 Pc x (blkL fac hne x)).2.dual.obj.X.obj).bim.ι ≤
      letDim k ℓ p kr
    rw [bndC_dual]
    obtain ⟨e', he'⟩ := exists_iso_PbkL fac hne Xp hXp hXp0 (blkL fac hne x) x
    refine (card_le_of_isometry Gn.ranges e' he').trans ((card_path_le Gn _ hpt hkr _).trans ?_)
    rw [length_dualW]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_right 1 p) _).trans (hlen _))

end ExtendedParts

end SymPlGH.Decision.Loops.Cut
