module

public import SymPlGH.Decision.Compile.Bal.Univ.Sound

/-!
# Every typed diagram is an expression

Lemma 43.1, computing the list: single typed diagrams are enumerated in size order, each a finite expression
in the listed maps, identities, composition, tensor and adjoint. When the typed generator list contains both
cups and all flips (`HasStd`), every typed diagram of the standard generators is, up to its value at every
ordinary reading, the decoding of a diagram expression (`exists_encD`); the caps are the adjoint
cups. The typed generators of a shape
with the symmetric letters `D, D̄` and the cups listed first have this property (`hasStd_ugens`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix
open scoped Matrix Kronecker

namespace Univ

/-- Both cups and all flips occur among the typed generators. -/
structure HasStd (gs : GenL) : Prop where
  cup : ∀ b : Bool, ∃ k, stdAt gs k = some ⟨.empty, .tensor (.letter b) (.letter (!b)), .coev b⟩
  flip : ∀ a b : Bool, ∃ k, stdAt gs k =
    some ⟨.tensor (.letter a) (.letter b), .tensor (.letter b) (.letter a), .flip a b⟩

/-- The word in letter numbers of a word in `D, D̄`. -/
def wE : Word Bool → Word ℕ
  | .empty => .empty
  | .letter b => .letter (if b then 0 else 1)
  | .tensor X Y => .tensor (wE X) (wE Y)

/-- Decoding the encoding of a Boolean word gives it back. -/
theorem wB_wE : ∀ X : Word Bool, wB (wE X) = X
  | .empty => rfl
  | .letter b => by cases b <;> rfl
  | .tensor X Y => by
    show Word.tensor (wB (wE X)) (wB (wE Y)) = _
    rw [wB_wE X, wB_wE Y]

variable {gs : GenL} (hs : HasStd gs)

/-- The expression of a standard generator. -/
def encS : {X Y : Word Bool} → Std (GG gs) X Y → UTm
  | _, _, .given g => .gen g.1
  | _, _, .coev b => .gen (hs.cup b).choose
  | _, _, .ev true => .adj (.gen (hs.cup false).choose)
  | _, _, .ev false => .adj (.gen (hs.cup true).choose)
  | _, _, .flip a b => .gen (hs.flip a b).choose

/-- **The expression of a typed diagram.** -/
def encD : {X Y : Word Bool} → Diagram (Std (GG gs)) X Y → UTm
  | _, _, .gen g => encS hs g
  | _, _, .id X => .id (wE X)
  | _, _, .assoc X Y Z => .assoc (wE X) (wE Y) (wE Z)
  | _, _, .unitL X => .lu (wE X)
  | _, _, .unitR X => .ru (wE X)
  | _, _, .comp f g => .comp (encD f) (encD g)
  | _, _, .tensor f g => .tensor (encD f) (encD g)
  | _, _, .adjoint f => .adj (encD f)

variable {n : ℕ}

/-- The standard reading of an evaluation is the adjoint of the reading of the coevaluation. -/
theorem stdRead_ev (t : Reading (GG gs) n) (b : Bool) :
    stdRead n t (Std.ev (G := GG gs) b) =
      (stdRead n t (Std.coev (G := GG gs) (!b)) :
        Word.Mat (fun _ : Bool => n) .empty (.tensor (.letter (!b)) (.letter (!!b))))ᴴ := by
  cases b <;>
  · ext ⟨x, y⟩ ⟨⟩
    simp only [stdRead, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs <;> simp

/-- **Every typed diagram decodes from its expression**, with the same value at every ordinary
reading. -/
theorem exists_encD (t : Reading (GG gs) n) : ∀ {X Y : Word Bool} (D : Diagram (Std (GG gs)) X Y),
    ∃ D' : Diagram (Std (GG gs)) X Y, decD gs (encD hs D) = some ⟨X, Y, D'⟩ ∧
      (reading (Std (GG gs)) (stdRead n t)).read' D' = (reading (Std (GG gs)) (stdRead n t)).read' D
  | _, _, .gen (.given g) => by
    obtain ⟨k, hk, h0, rfl, rfl⟩ := g
    refine ⟨.gen (.given ⟨k, hk, h0, rfl, rfl⟩), ?_, rfl⟩
    simp only [encD, encS, decD, stdAt, dite_of hk, dite_of h0, Option.map_some]
  | _, _, .gen (.coev b) => by
    refine ⟨.gen (.coev b), ?_, rfl⟩
    simp only [encD, encS, decD, (hs.cup b).choose_spec, Option.map_some]
  | _, _, .gen (.ev true) => by
    refine ⟨.adjoint (.gen (.coev false)), ?_, ?_⟩
    · simp only [encD, encS, decD, (hs.cup false).choose_spec, Option.map_some]; rfl
    · show (stdRead n t (Std.coev (G := GG gs) false))ᴴ = stdRead n t (Std.ev (G := GG gs) true)
      rw [stdRead_ev]; rfl
  | _, _, .gen (.ev false) => by
    refine ⟨.adjoint (.gen (.coev true)), ?_, ?_⟩
    · simp only [encD, encS, decD, (hs.cup true).choose_spec, Option.map_some]; rfl
    · show (stdRead n t (Std.coev (G := GG gs) true))ᴴ = stdRead n t (Std.ev (G := GG gs) false)
      rw [stdRead_ev]; rfl
  | _, _, .gen (.flip a b) => by
    refine ⟨.gen (.flip a b), ?_, rfl⟩
    simp only [encD, encS, decD, (hs.flip a b).choose_spec, Option.map_some]
  | _, _, .id X => ⟨.id X, by simp only [encD, decD]; rw [wB_wE], rfl⟩
  | _, _, .assoc X Y Z => ⟨.assoc X Y Z, by simp only [encD, decD]; rw [wB_wE, wB_wE, wB_wE], rfl⟩
  | _, _, .unitL X => ⟨.unitL X, by simp only [encD, decD]; rw [wB_wE], rfl⟩
  | _, _, .unitR X => ⟨.unitR X, by simp only [encD, decD]; rw [wB_wE], rfl⟩
  | _, _, .comp f g => by
    obtain ⟨F, hF, eF⟩ := exists_encD t f
    obtain ⟨G, hG, eG⟩ := exists_encD t g
    refine ⟨.comp F G, ?_, ?_⟩
    · simp only [encD, decD, hF, hG, dite_true]
    · show _ * _ = _ * _
      rw [eF, eG]
  | _, _, .tensor f g => by
    obtain ⟨F, hF, eF⟩ := exists_encD t f
    obtain ⟨G, hG, eG⟩ := exists_encD t g
    refine ⟨.tensor F G, ?_, ?_⟩
    · simp only [encD, decD, hF, hG]
    · show _ ⊗ₖ _ = _ ⊗ₖ _
      rw [eF, eG]
  | _, _, .adjoint f => by
    obtain ⟨F, hF, eF⟩ := exists_encD t f
    refine ⟨.adjoint F, ?_, ?_⟩
    · simp only [encD, decD, hF, Option.map_some]
    · show (_ : Word.Mat _ _ _)ᴴ = (_ : Word.Mat _ _ _)ᴴ
      rw [eF]

end Univ

open Univ in
/-- The universal generators of a shape satisfying the symmetric shape conditions contain the
    standard generators. -/
theorem hasStd_ugens {s : Shape} (hok : s.SymShapeOK) : Univ.HasStd s.ugens := by
  have gok := gsOK_ugens hok
  have hlen : s.allSym.length = s.symGens.length + 4 := by
    simp [Shape.allSym, swapGens_two hok.nsym]
  have h2 := hok.two
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · refine ⟨if b then 0 else 1, ?_⟩
    have hk : (if b then 0 else 1) < s.ugens.length := by rw [ugens_length]; split <;> omega
    obtain ⟨d, hd, h1, h2'⟩ := gok _ hk
    have hkind : gkind s.ugens (if b then 0 else 1) = if b then 1 else 2 := by
      rw [gkind, ugens_getD s (by rwa [ugens_length] at hk)]
      cases b <;> rfl
    unfold Univ.stdAt at hd ⊢
    rw [dite_of hk] at hd ⊢
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hkind hd ⊢
      rw [dite_of_not (by rw [hkind]; decide), ite_of_not (by rw [hkind]; decide), ite_of hkind]
    · simp only [ite_true] at hkind hd ⊢
      rw [dite_of_not (by rw [hkind]; decide), ite_of hkind]
  · have key : ∀ m < 4, ∃ _ : s.symGens.length + m < s.ugens.length,
        gkind s.ugens (s.symGens.length + m) = 5 ∧
        gsrc s.ugens (s.symGens.length + m) = wB (decW (s.swapGens.getD m ([], [], 0)).1) := by
      intro m hm
      have hk' : s.symGens.length + m < s.allSym.length := by omega
      refine ⟨by rw [ugens_length]; exact hk', ?_, ?_⟩
      · rw [gkind, ugens_getD s hk']
        show s.ukind (s.symGens.length + m) = 5
        unfold Shape.ukind
        rw [ite_of_not (by omega), ite_of_not (by omega), ite_of (by omega)]
      · rw [gsrc, ugens_getD s hk', Shape.gen, Shape.allSym,
          List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    have fin : ∀ m (hm : m < 4), wB (decW (s.swapGens.getD m ([], [], 0)).1) = .tensor (.letter a) (.letter b) →
        ∃ k, stdAt s.ugens k = some ⟨.tensor (.letter a) (.letter b), .tensor (.letter b) (.letter a), .flip a b⟩ := by
      intro m hm hw
      obtain ⟨hk, hkind, hsrc⟩ := key m hm
      refine ⟨s.symGens.length + m, ?_⟩
      unfold stdAt
      rw [dite_of hk, dite_of_not (by rw [hkind]; decide), ite_of_not (by rw [hkind]; decide),
        ite_of_not (by rw [hkind]; decide), ite_of (by rw [hkind]), hsrc, hw]
    cases a <;> cases b
    · exact fin 3 (by decide) (by rw [swapGens_two hok.nsym]; rfl)
    · exact fin 2 (by decide) (by rw [swapGens_two hok.nsym]; rfl)
    · exact fin 1 (by decide) (by rw [swapGens_two hok.nsym]; rfl)
    · exact fin 0 (by decide) (by rw [swapGens_two hok.nsym]; rfl)

end SymPlGH.Decision.Compile.Bal
