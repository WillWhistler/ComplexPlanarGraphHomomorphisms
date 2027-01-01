module

public import SymPlGH.Decision.Compile.Bal.Univ.SymDecode
public import SymPlGH.Decision.Compile.Bal.Univ.Words
public import SymPlGH.Decision.Compile.Bal.Univ.GenSym
public import SymPlGH.Decision.Compile.Bal.Univ.ModelFlat
public import SymPlGH.Decision.Compile.Bal.Univ.CornerFibre
public import SymPlGH.Decision.Compile.Bal.Univ.Notation

/-!
# The symmetric category of the generated maps of a model

Lemma 43.1: both snakes, involutivity, the three-letter braid equations, that the swap carries one cup to the
other, and the sliding of each letter through each tensor, cup and cap by the swaps are checked; this gives a
symmetric dagger category `𝒮` of generated maps.

For data read from a shape with the two symmetric letters `D` (letter `0`) and `D̄` (letter `1`), the
cups listed first, passing the map tests and the checks of the symmetry, the identities of the
symmetry hold between the maps of the data (`Model.symPairs_eq` read through `Model.val_eq_of_pair`):
the swaps of the data are unitary and involutive and every letter slides through every symmetric
generator (`Model.gen_swap_checks`), so the passages are central letters of the category of generated
maps (`Words.genLetters`); the listed cups are conjugate (`Model.gen_cups`) and exchanged by the swap
(`Model.gen_exchanged`). The states of the generated maps on a word without empty leaves span at most
`p ^ wlen` dimensions, `p = dim D` (`Model.finrank_genStates_le`), and the endomorphisms of the
unit at most `k` (`Model.finrank_genUnit_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres Univ

/-- Central letters restricted along a map of letters. -/
def _root_.SymPlGH.Decision.Spaces.Sharp.CentralLetters.comap {C : Type*} [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {Λ Λ' : Type} {D : Λ → C} {d : SymPlGH.MonoidalDagger C} (Z : CentralLetters D d) (β : Λ' → Λ) :
    CentralLetters (fun b => D (β b)) d where
  hb b Y := Z.hb (β b) Y
  natural b _ _ f := Z.natural (β b) f
  tensor b Y Y' := Z.tensor (β b) Y Y'
  unit b := Z.unit (β b)
  unitary b Y := Z.unitary (β b) Y
  unitary' b Y := Z.unitary' (β b) Y
  symm a b := Z.symm (β a) (β b)

namespace Shape

variable {s : Shape}

/-- The symmetric letter of `D` (`true`, letter `0`) and of `D̄` (`false`, letter `1`). -/
def sB (hn : s.nsym = 2) (b : Bool) : s.Sym := ⟨if b then 0 else 1, by split <;> omega⟩

/-- The symmetric letter of a sign has index zero exactly for the first sign. -/
theorem decide_sB (hn : s.nsym = 2) (b : Bool) : decide ((sB hn b).val = 0) = b := by
  cases b <;> rfl

/-- With two symmetric letters, the letter of the Boolean `a = 0` is `a`. -/
theorem sB_decide (hn : s.nsym = 2) (a : s.Sym) : sB hn (decide (a.val = 0)) = a := by
  obtain ⟨v, hv⟩ := a
  have : v < 2 := hn ▸ hv
  interval_cases v <;> rfl

/-- The numbered word of the code of a symmetric letter is that letter. -/
theorem wS_letter_val (a : s.Sym) : s.wS (.letter a.val) = .letter a := by
  simp [wS, wdec, decS, a.isLt]

/-- A code of at least two gives the empty numbered word. -/
theorem wS_letter_ge (hn : s.nsym = 2) {c : ℕ} (hc : 2 ≤ c) : s.wS (.letter c) = .empty := by
  simp only [wS, wdec, decS]
  rw [dite_of_not (by omega)]
  rfl

/-- A code below two gives the corresponding letter. -/
theorem wS_letter_lt (hn : s.nsym = 2) {c : ℕ} (hc : c < 2) :
    s.wS (.letter c) = .letter ⟨c, hn ▸ hc⟩ := by
  simp [wS, wdec, decS, hn, hc]

/-- With two symmetric letters, the swap of `a, b` is the symmetric generator at position
    `|symGens| + 2a + b`. -/
theorem allSym_swap (hn : s.nsym = 2) (a b : s.Sym) :
    s.symGens.length + 2 * a.val + b.val < s.allSym.length ∧
      s.gen (s.symGens.length + 2 * a.val + b.val) =
        (encW (.tensor (.letter a.val) (.letter b.val)), encW (.tensor (.letter b.val) (.letter a.val)),
          s.swapIdx a b) := by
  have ha : a.val < 2 := hn ▸ a.isLt
  have hb : b.val < 2 := hn ▸ b.isLt
  have hsw : s.swapGens = [(encW (.tensor (.letter 0) (.letter 0)), encW (.tensor (.letter 0) (.letter 0)),
      s.swapIdx 0 0), (encW (.tensor (.letter 0) (.letter 1)), encW (.tensor (.letter 1) (.letter 0)),
      s.swapIdx 0 1), (encW (.tensor (.letter 1) (.letter 0)), encW (.tensor (.letter 0) (.letter 1)),
      s.swapIdx 1 0), (encW (.tensor (.letter 1) (.letter 1)), encW (.tensor (.letter 1) (.letter 1)),
      s.swapIdx 1 1)] := by
    simp [swapGens, hn, List.range_succ]
  refine ⟨?_, ?_⟩
  · rw [allSym, List.length_append, hsw]; simp; omega
  · rw [gen, allSym, List.getD_append_right _ _ _ _ (by omega), hsw,
      show s.symGens.length + 2 * a.val + b.val - s.symGens.length = 2 * a.val + b.val by omega]
    obtain ⟨av, _⟩ := a
    obtain ⟨bv, _⟩ := b
    simp only at ha hb ⊢
    interval_cases av <;> interval_cases bv <;> simp

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Dt : M.WData}

/-! ### Values of the generators -/

/-- The value of the term of generator `k` is the base map of the `k`-th symmetric generator
    between its canonical words. -/
theorem tv_gen {k : ℕ} (hk : k < s.allSym.length) :
    M.tv (.gen k) = some ⟨s.canonS (s.gen k).1, s.canonS (s.gen k).2.1, M.base (s.gen k)⟩ := by
  simp [tv, hk]

/-- With correctly read slots, the base map of the `k`-th symmetric generator reads as its slot
    matrix. -/
theorem read_base (hS : M.SlotsRead) {k : ℕ} (hk : k < s.allSym.length) :
    M.r.read (M.base (s.gen k)) = s.mat A (s.gen k).2.2 :=
  M.read_ofR (hr_of_slots hS _ (Shape.gen_mem s hk))

variable {M}

/-- The value of a swap generator term is the swap of the data. -/
theorem tv_swap (hD : Dt.Matches) (hS : M.SlotsRead) (hn : s.nsym = 2) (a b : s.Sym) :
    M.tv (.gen (s.symGens.length + 2 * a.val + b.val)) =
      some ⟨.tensor (.letter a) (.letter b), .tensor (.letter b) (.letter a), Dt.P.swap a b⟩ := by
  obtain ⟨hk, hg⟩ := Shape.allSym_swap hn a b
  rw [M.tv_gen hk]
  congr 1
  refine sigma_eq_of_read ?_ ?_ _ _ ?_
  · rw [hg]; exact canonS_pair a b
  · rw [hg]; exact canonS_pair b a
  · rw [M.read_base hS hk, hD.swap, hg]

/-! ### The cups -/

/-- Under the symmetric shape conditions, the first two generators are cups from the empty word,
    onto the two symmetric letters in one order and in the other. -/
theorem canonS_cups (hok : s.SymShapeOK) :
    s.canonS (s.gen 0).1 = .empty ∧
      s.canonS (s.gen 0).2.1 = .tensor (.letter (Shape.sB hok.nsym true)) (.letter (Shape.sB hok.nsym false)) ∧
      s.canonS (s.gen 1).1 = .empty ∧
      s.canonS (s.gen 1).2.1 = .tensor (.letter (Shape.sB hok.nsym false)) (.letter (Shape.sB hok.nsym true)) := by
  have hn := hok.nsym
  have e : ∀ l : List ℕ, wordB (s.canonS l) = wB (decW l) := fun l => (_root_.SymPlGH.Decision.Compile.Bal.wB_wS hn _).symm
  have hw : ∀ b c : Bool, wordB (.tensor (.letter (Shape.sB hn b)) (.letter (Shape.sB hn c)) : Word s.Sym) =
      .tensor (.letter b) (.letter c) := fun b c => by
    change Word.tensor (wordB (.letter (Shape.sB hn b))) (wordB (.letter (Shape.sB hn c))) = _
    rw [_root_.SymPlGH.Decision.Compile.Bal.wordB_letter hn, _root_.SymPlGH.Decision.Compile.Bal.wordB_letter hn, Shape.decide_sB, Shape.decide_sB]
  refine ⟨_root_.SymPlGH.Decision.Compile.Bal.wordB_injective hn ?_, _root_.SymPlGH.Decision.Compile.Bal.wordB_injective hn ?_, _root_.SymPlGH.Decision.Compile.Bal.wordB_injective hn ?_,
    _root_.SymPlGH.Decision.Compile.Bal.wordB_injective hn ?_⟩
  · rw [e]; exact hok.cup0.1
  · rw [e, hw]; exact hok.cup0.2
  · rw [e]; exact hok.cup1.1
  · rw [e, hw]; exact hok.cup1.2

/-- The first two generator indices are symmetric generators. -/
theorem gen_lt_two (hok : s.SymShapeOK) {k : ℕ} (hk : k < 2) : k < s.allSym.length := by
  have := hok.two; simp only [Shape.allSym, List.length_append]; omega

variable (M) in
/-- The cup `s : 1 → D D̄` of the data. -/
def cupS (hn : s.nsym = 2) :
    real M.D .empty ⟶ real M.D (.tensor (.letter (Shape.sB hn true)) (.letter (Shape.sB hn false))) :=
  M.ofR (s.mat A (s.gen 0).2.2)

variable (M) in
/-- The cup `r : 1 → D̄ D` of the data. -/
def cupR (hn : s.nsym = 2) :
    real M.D .empty ⟶ real M.D (.tensor (.letter (Shape.sB hn false)) (.letter (Shape.sB hn true))) :=
  M.ofR (s.mat A (s.gen 1).2.2)

/-- With correctly read slots, the cup `cupS` reads as the matrix of the first generator. -/
theorem read_cupS (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.r.read (M.cupS hok.nsym) = s.mat A (s.gen 0).2.2 := by
  have h := hr_of_slots hS _ (Shape.gen_mem s (gen_lt_two hok (by omega : 0 < 2)))
  rw [(canonS_cups hok).1, (canonS_cups hok).2.1] at h
  exact M.read_ofR h

/-- With correctly read slots, the cup `cupR` reads as the matrix of the second generator. -/
theorem read_cupR (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.r.read (M.cupR hok.nsym) = s.mat A (s.gen 1).2.2 := by
  have h := hr_of_slots hS _ (Shape.gen_mem s (gen_lt_two hok (by omega : 1 < 2)))
  rw [(canonS_cups hok).2.2.1, (canonS_cups hok).2.2.2] at h
  exact M.read_ofR h

/-- The value of generator zero is the first cup. -/
theorem tv_cupS (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.tv (.gen 0) = some ⟨.empty, _, M.cupS hok.nsym⟩ := by
  have hk := gen_lt_two hok (by omega : 0 < 2)
  rw [M.tv_gen hk]
  exact congrArg some (sigma_eq_of_read (canonS_cups hok).1 (canonS_cups hok).2.1 _ _
    ((M.read_base hS hk).trans (read_cupS hS hok).symm))

/-- The value of generator one is the second cup. -/
theorem tv_cupR (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.tv (.gen 1) = some ⟨.empty, _, M.cupR hok.nsym⟩ := by
  have hk := gen_lt_two hok (by omega : 1 < 2)
  rw [M.tv_gen hk]
  exact congrArg some (sigma_eq_of_read (canonS_cups hok).2.2.1 (canonS_cups hok).2.2.2 _ _
    ((M.read_base hS hk).trans (read_cupR hS hok).symm))

/-- In matching data with correctly read slots, the cup `cupS` is a generator of the symmetric
    spaces. -/
theorem cupS_mem (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.cupS hok.nsym ∈ Dt.gens _ _ :=
  (hD.gens _ _ _).2 ⟨s.gen 0, Shape.gen_mem s (gen_lt_two hok (by omega : 0 < 2)),
    (canonS_cups hok).1.symm, (canonS_cups hok).2.1.symm, read_cupS hS hok⟩

/-- In matching data with correctly read slots, the cup `cupR` is a generator of the symmetric
    spaces. -/
theorem cupR_mem (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK) :
    M.cupR hok.nsym ∈ Dt.gens _ _ :=
  (hD.gens _ _ _).2 ⟨s.gen 1, Shape.gen_mem s (gen_lt_two hok (by omega : 1 < 2)),
    (canonS_cups hok).2.2.1.symm, (canonS_cups hok).2.2.2.symm, read_cupR hS hok⟩

/-! ### The swaps of the generated maps -/

open scoped Notation.W

/-- The swaps of the data as generated maps. -/
def swG (hD : Dt.Matches) (a b : s.Sym) :
    W⟨.tensor (.letter a) (.letter b)⟩ ⟶ W⟨.tensor (.letter b) (.letter a)⟩ :=
  ⟨Dt.P.swap a b, swap_mem_sym hD a b⟩

/-- The value of the passage through the empty word is the unitors. -/
theorem tv_passE (a : s.Sym) :
    M.tv (passE a.val) = some ⟨.tensor (.letter a) .empty, .tensor .empty (.letter a),
      (ρ_ (M.D a)).hom ≫ (λ_ (M.D a)).inv⟩ := by
  have h1 : M.tv (.ru (.letter a.val)) = some ⟨.tensor (.letter a) .empty, .letter a, (ρ_ (M.D a)).hom⟩ := by
    simp only [tv]; rw [Shape.wS_letter_val]
  have h2 : M.tv (.luI (.letter a.val)) = some ⟨.letter a, .tensor .empty (.letter a), (λ_ (M.D a)).inv⟩ := by
    simp only [tv]; rw [Shape.wS_letter_val]
  exact tv_comp_eq h1 h2

/-- The value of the passage term of a letter through a word is the passage through its numbered
    word. -/
theorem tv_passT (hD : Dt.Matches) (hS : M.SlotsRead) (hn : s.nsym = 2) (a : s.Sym) :
    ∀ W : Word ℕ, M.tv (passT a.val s.symGens.length W) =
      some ⟨.tensor (.letter a) (s.wS W), .tensor (s.wS W) (.letter a), (gpass (swG hD) a (s.wS W)).1⟩
  | .empty => tv_passE a
  | .letter c => by
    by_cases hc : c < 2
    · simp only [passT, hc, ↓reduceIte]
      rw [Shape.wS_letter_lt hn hc]
      exact tv_swap hD hS hn a ⟨c, hn ▸ hc⟩
    · simp only [passT, hc, ↓reduceIte]
      rw [Shape.wS_letter_ge hn (by omega)]
      exact tv_passE a
  | .tensor U V => by
    have hU := tv_passT hD hS hn a U
    have hV := tv_passT hD hS hn a V
    have h1 : M.tv (.assocI (.letter a.val) U V) = some ⟨.tensor (.letter a) (.tensor (s.wS U) (s.wS V)),
        .tensor (.tensor (.letter a) (s.wS U)) (s.wS V), (α_ (M.D a) _ _).inv⟩ := by
      simp only [tv]; rw [Shape.wS_letter_val]
    have h2 : M.tv (.assoc U (.letter a.val) V) = some ⟨.tensor (.tensor (s.wS U) (.letter a)) (s.wS V),
        .tensor (s.wS U) (.tensor (.letter a) (s.wS V)), (α_ _ (M.D a) _).hom⟩ := by
      simp only [tv]; rw [Shape.wS_letter_val]
    have h3 : M.tv (.assocI U V (.letter a.val)) = some ⟨.tensor (s.wS U) (.tensor (s.wS V) (.letter a)),
        .tensor (.tensor (s.wS U) (s.wS V)) (.letter a), (α_ _ _ (M.D a)).inv⟩ := by
      simp only [tv]; rw [Shape.wS_letter_val]
    have hidU : M.tv (.id U) = some ⟨s.wS U, s.wS U, 𝟙 _⟩ := rfl
    have hidV : M.tv (.id V) = some ⟨s.wS V, s.wS V, 𝟙 _⟩ := rfl
    simp only [passT]
    rw [tv_comp_eq h1 (tv_comp_eq (tv_tensor_eq hU hidV) (tv_comp_eq h2
      (tv_comp_eq (tv_tensor_eq hidU hV) h3)))]
    simp only [tensorHom_id, id_tensorHom]
    rfl

/-! ### The identities of the symmetry in the model -/

/-- The two terms of every listed symmetry pair have the same value. -/
theorem pair_of_mem (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK) {t₁ t₂ : UTm}
    (hq : (encT t₁, encT t₂) ∈ s.symPairs) :
    ∃ (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V),
      M.tv t₁ = some ⟨U, V, f⟩ ∧ M.tv t₂ = some ⟨U, V, f⟩ := by
  obtain ⟨U, V, f, h₁, h₂⟩ := M.symPairs_eq hS hsym hok _ hq
  rw [decT_encT, Option.bind_some] at h₁ h₂
  exact ⟨U, V, f, h₁, h₂⟩

/-- The value of the identity term of a letter is the identity. -/
theorem tv_id_letter (a : s.Sym) : M.tv (.id (.letter a.val)) = some ⟨.letter a, .letter a, 𝟙 _⟩ := by
  simp only [tv]; rw [Shape.wS_letter_val]

/-- Under the symmetry checks the adjoint of a swap is the reverse swap. -/
theorem swap_adjoint (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)
    (a b : s.Sym) : M.d.adjoint (Dt.P.swap a b) = Dt.P.swap b a := by
  have hn := hok.nsym
  have hq := s.swapPairs_mem (lt_of_lt_of_eq a.isLt hn) (lt_of_lt_of_eq b.isLt hn) (List.mem_cons_self ..)
  rw [swapPair1_eq] at hq
  exact val_eq_of_pair (tv_adj_eq (tv_swap hD hS hn a b)) (tv_swap hD hS hn b a)
    (pair_of_mem hS hsym hok hq)

/-- Under the symmetry checks swapping twice is the identity. -/
theorem swap_invol (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)
    (a b : s.Sym) : Dt.P.swap a b ≫ Dt.P.swap b a = 𝟙 _ := by
  have hn := hok.nsym
  have hq := s.swapPairs_mem (lt_of_lt_of_eq a.isLt hn) (lt_of_lt_of_eq b.isLt hn)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [swapPair2_eq] at hq
  have hid : M.tv (.id (.tensor (.letter a.val) (.letter b.val))) =
      some ⟨.tensor (.letter a) (.letter b), .tensor (.letter a) (.letter b), 𝟙 _⟩ := by
    have hw : s.wS (.tensor (.letter a.val) (.letter b.val)) = .tensor (.letter a) (.letter b) := by
      change Word.tensor (s.wS (.letter a.val)) (s.wS (.letter b.val)) = _
      rw [Shape.wS_letter_val, Shape.wS_letter_val]
    simp only [tv]; rw [hw]
  exact val_eq_of_pair (tv_comp_eq (tv_swap hD hS hn a b) (tv_swap hD hS hn b a)) hid
    (pair_of_mem hS hsym hok hq)

/-- Under the symmetry checks every symmetric letter slides through every generator. -/
theorem gen_slide (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)
    {k : ℕ} (hk : k < s.allSym.length) (a : s.Sym) :
    M.D a ◁ M.base (s.gen k) ≫ (gpass (swG hD) a (s.canonS (s.gen k).2.1)).1 =
      (gpass (swG hD) a (s.canonS (s.gen k).1)).1 ≫ M.base (s.gen k) ▷ M.D a := by
  have hn := hok.nsym
  have hq := s.slidePair_mem hk (lt_of_lt_of_eq a.isLt hn)
  rw [slidePair_eq] at hq
  have h₁ := tv_comp_eq (tv_tensor_eq (tv_id_letter a) (M.tv_gen hk))
    (tv_passT hD hS hn a (decW (s.gen k).2.1) :
      M.tv _ = some ⟨.tensor (.letter a) (s.canonS (s.gen k).2.1), _, _⟩)
  have h₂ := tv_comp_eq (tv_passT hD hS hn a (decW (s.gen k).1) :
      M.tv _ = some ⟨.tensor (.letter a) (s.canonS (s.gen k).1), .tensor (s.canonS (s.gen k).1) (.letter a), _⟩)
    (tv_tensor_eq (M.tv_gen hk) (tv_id_letter a))
  have e := val_eq_of_pair h₁ h₂ (pair_of_mem hS hsym hok hq)
  rw [← id_tensorHom, ← tensorHom_id]
  exact e

/-- **The checks on the swaps hold for the data.** -/
theorem gen_swap_checks (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A)
    (hok : s.SymShapeOK) : GenSwapChecks (swG hD) where
  adjoint a b := Subtype.ext (swap_adjoint hD hS hsym hok a b)
  involutive a b := Subtype.ext (swap_invol hD hS hsym hok a b)
  slide := by
    intro X Y g hg a
    obtain ⟨e, he, hX, hY, hr⟩ := (hD.gens X Y g.1).1 hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    have hgk : s.allSym[k] = s.gen k := by rw [Shape.gen, List.getD_eq_getElem]
    rw [hgk] at hX hY hr
    subst hX hY
    have hb : g.1 = M.base (s.gen k) := M.r.read_injective (hr.trans (M.read_base hS hk).symm)
    unfold GSlides
    apply Subtype.ext
    change M.D a ◁ g.1 ≫ (gpass (swG hD) a _).1 = (gpass (swG hD) a _).1 ≫ g.1 ▷ M.D a
    rw [hb]
    exact gen_slide hD hS hsym hok hk a

/-! ### Central letters and cups of the generated maps -/

variable (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)

/-- **The central letters `D`, `D̄` of the generated maps.** -/
def genZ : CentralLetters (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩)
    (SymCat.dagger (genSpaces M.d Dt.gens)) :=
  (genLetters (swG hD) (gen_swap_checks hD hS hsym hok)).comap (Shape.sB hok.nsym)

/-- The cup `s` as a generated map. -/
def genS : 𝟙_ (GenCat M.d Dt.gens) ⟶ W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym false)⟩ :=
  ⟨M.cupS hok.nsym, gen_mem_genSpaces _ _ (cupS_mem hD hS hok)⟩

/-- The cup `r` as a generated map. -/
def genR : 𝟙_ (GenCat M.d Dt.gens) ⟶ W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym true)⟩ :=
  ⟨M.cupR hok.nsym, gen_mem_genSpaces _ _ (cupR_mem hD hS hok)⟩

include hsym in
/-- **The cups of the generated maps are conjugate.** -/
theorem gen_cups : ConjugateCups (GenCat M.d Dt.gens) (SymCat.dagger (genSpaces M.d Dt.gens))
    (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) (genR hD hS hok) (genS hD hS hok) := by
  have hn := hok.nsym
  have hl : ∀ b : Bool, M.tv (.luI (.letter (Shape.sB hn b).val)) =
      some ⟨.letter (Shape.sB hn b), .tensor .empty (.letter (Shape.sB hn b)), (λ_ _).inv⟩ := fun b => by
    simp only [tv]; rw [Shape.wS_letter_val]
  have hru : ∀ b : Bool, M.tv (.ru (.letter (Shape.sB hn b).val)) =
      some ⟨.tensor (.letter (Shape.sB hn b)) .empty, .letter (Shape.sB hn b), (ρ_ _).hom⟩ := fun b => by
    simp only [tv]; rw [Shape.wS_letter_val]
  have has : ∀ b c : Bool, M.tv (.assoc (.letter (Shape.sB hn b).val) (.letter (Shape.sB hn c).val)
      (.letter (Shape.sB hn b).val)) = some ⟨.tensor (.tensor (.letter (Shape.sB hn b))
        (.letter (Shape.sB hn c))) (.letter (Shape.sB hn b)), .tensor (.letter (Shape.sB hn b))
        (.tensor (.letter (Shape.sB hn c)) (.letter (Shape.sB hn b))), (α_ _ _ _).hom⟩ := fun b c => by
    simp only [tv]; rw [Shape.wS_letter_val, Shape.wS_letter_val]
  constructor
  · have hq := s.snake1_mem
    rw [snake1_eq] at hq
    have e := val_eq_of_pair (tv_comp_eq (hl true) (tv_comp_eq
      (tv_tensor_eq (tv_cupS hS hok) (tv_id_letter (Shape.sB hn true)))
      (tv_comp_eq (has true false) (tv_comp_eq
        (tv_tensor_eq (tv_id_letter (Shape.sB hn true)) (tv_adj_eq (tv_cupR hS hok)))
        (hru true))))) (tv_id_letter (Shape.sB hn true)) (pair_of_mem hS hsym hok hq)
    apply Subtype.ext
    rw [tensorHom_id, id_tensorHom] at e
    exact e
  · have hq := s.snake2_mem
    rw [snake2_eq] at hq
    have e := val_eq_of_pair (tv_comp_eq (hl false) (tv_comp_eq
      (tv_tensor_eq (tv_cupR hS hok) (tv_id_letter (Shape.sB hn false)))
      (tv_comp_eq (has false true) (tv_comp_eq
        (tv_tensor_eq (tv_id_letter (Shape.sB hn false)) (tv_adj_eq (tv_cupS hS hok)))
        (hru false))))) (tv_id_letter (Shape.sB hn false)) (pair_of_mem hS hsym hok hq)
    apply Subtype.ext
    rw [tensorHom_id, id_tensorHom] at e
    exact e

/-- **The swap carries one cup of the generated maps to the other.** -/
theorem gen_exchanged :
    genS hD hS hok ≫ (genZ hD hS hsym hok).hb true W⟨.letter (Shape.sB hok.nsym false)⟩ =
      genR hD hS hok := by
  have hn := hok.nsym
  have hq := s.exchPair_mem
  rw [exchPair_eq] at hq
  apply Subtype.ext
  exact val_eq_of_pair (tv_comp_eq (tv_cupS hS hok)
    (tv_swap hD hS hn (Shape.sB hn true) (Shape.sB hn false))) (tv_cupR hS hok)
    (pair_of_mem hS hsym hok hq)

/-! ### Sizes of the states of the generated maps -/

omit hD hS hsym in
/-- The size of a realized word of `n` letters without empty factors is the dimension of the
    reference letter to the `n`. -/
theorem osz_word (hok : s.SymShapeOK) : ∀ w : Word Bool, NoEmpty w →
    M.r.osz (real M.D (SymCat.word (genSpaces M.d Dt.gens) (real (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) w))) =
      s.dim 0 ^ Fibres.wlen w
  | .empty, h => h.elim
  | .letter b, _ => by
    change szL M.r.dim (M.r.ol (M.Lt ((Shape.sB hok.nsym b).val + 1))) = _
    rw [M.ol_Lt _ (by omega)]
    simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      M.dim_eq _ (Shape.sym_le (Shape.sB hok.nsym b)), Shape.cdim, Fibres.wlen, pow_one]
    cases b
    · simp [Shape.sB, hok.dim]
    · simp [Shape.sB]
  | .tensor X Y, h => by
    change szL M.r.dim (M.r.ol (real M.D (SymCat.word (genSpaces M.d Dt.gens) (real (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) X)) ⊗
      real M.D (SymCat.word (genSpaces M.d Dt.gens) (real (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) Y)))) = _
    rw [M.r.ol_tensor, szL_append]
    change M.r.osz _ * M.r.osz _ = _
    rw [osz_word hok X h.1, osz_word hok Y h.2, Fibres.wlen, pow_add]

omit hD hS hsym in
/-- **The states of the generated maps on a word without empty leaves span at most `p ^ wlen`
dimensions.** -/
theorem finrank_genStates_le (hA : s.ActionChecks A) (hok : s.SymShapeOK) (w : Word Bool)
    (hw : NoEmpty w) :
    Module.finrank ℂ (𝟙_ (GenCat M.d Dt.gens) ⟶ real (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) w) ≤
      s.dim 0 ^ Fibres.wlen w := by
  have := FlatCat.finiteDimensional M.r (𝟙_ M.C)
    (real M.D (SymCat.word (genSpaces M.d Dt.gens) (real (fun b => W⟨.letter (Shape.sB hok.nsym b)⟩) w)))
  refine (Submodule.finrank_le _).trans ((M.finrank_states_le hA _).trans (osz_word hok w hw).le)

omit hD hS hsym hok in
/-- **The endomorphisms of the unit of the generated maps span at most `k` dimensions.** -/
theorem finrank_genUnit_le (hA : s.ActionChecks A) :
    Module.finrank ℂ (𝟙_ (GenCat M.d Dt.gens) ⟶ 𝟙_ (GenCat M.d Dt.gens)) ≤ s.kdim := by
  have := FlatCat.finiteDimensional M.r (𝟙_ M.C) (𝟙_ M.C)
  exact (Submodule.finrank_le _).trans ((M.finrank_states_le hA _).trans M.osz_unit.le)

end Model




end SymPlGH.Decision.Compile.Bal
