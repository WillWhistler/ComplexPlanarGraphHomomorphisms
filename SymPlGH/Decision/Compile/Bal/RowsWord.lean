module

public import SymPlGH.Decision.Compile.Bal.RowsUnit

/-!
# The word encoding of a certificate in row form

See Section 43. The carrier letters (a predicate `P` on the general
letters) are encoded by their encoding slots, the other letters by zero, and the empty word by the
slot `η̂` of the unit of the reference. With the decoded unitor identities of the carrier letters and of
the empty word among the identities of the shape this is a word encoding of the model (`wordEnc_of`,
`WordEnc` of `WordDecode`). On words of carrier letters it is the encoding `wenc` with the encoding slots
(`wenc_carrier`), the value of the tokens `encOf` (`encOf_ok`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsEnc

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok
open Classical

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

local notation "v" => s.view
local notation "dm" => M.r.dim

/-- The literal sizes of the word encoding: the columns of the encoding slots on carrier letters. -/
def nLc (P : (s.Sym ⊕ s.Rem) → Prop) (L : List (ℕ × ℕ)) (x : s.Sym ⊕ s.Rem) : ℕ :=
  if P x then nLe L x else 0

/-- The letter encodings: the encoding slots on carrier letters, zero on the others. -/
def jLc (P : (s.Sym ⊕ s.Rem) → Prop) (A : ℕ → FM) (L : List (ℕ × ℕ)) (x : s.Sym ⊕ s.Rem) : FM :=
  if P x then jLe' A L x else 0

variable {L : List (ℕ × ℕ)} {P : (s.Sym ⊕ s.Rem) → Prop}

/-- **The word encoding of a certificate in row form.** -/
theorem wordEnc_of (hEx : s.Extra A) (hE : EncSizes L P) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas)
    {eta : ℕ} (her : s.rows eta = s.kdim) (hec : s.cols eta = 1)
    (hlu : ∀ x, P x → luId v bas eta (mcode x) (jOf L (mcode x)) ∈ s.extra)
    (hru : ∀ x, P x → ruId v bas eta (mcode x) (jOf L (mcode x)) ∈ s.extra)
    (hlu0 : luId v bas eta 0 eta ∈ s.extra) (hru0 : ruId v bas eta 0 eta ∈ s.extra) :
    WordEnc M.r (gl M.R M.D) (nLc P L) (jLc P A L) (s.mat A eta) := by
  have hd0 := dim_zero M
  have hol0 : M.r.ol (𝟙_ M.C) = [0] := by rw [M.r.ol_unit, M.u_eq]
  have hosz0 : M.r.osz (𝟙_ M.C) = s.kdim := by simp [FlatCat.osz, hol0, hd0]
  have heta : Boxed s.kdim 1 (s.mat A eta) := by rw [← her, ← hec]; exact boxed_mat eta
  have her' : s.rows eta = dm 0 := by rw [hd0, her]
  have hjl : ∀ x, P x → Boxed (dm (mcode x)) (nLe L x) (s.mat A (jOf L (mcode x))) := fun x hx => by
    rw [M.dim_eq _ (mcode_le x), ← hE.j_rows x hx]; exact boxed_mat _
  have hoszx : ∀ x, M.r.osz (gl M.R M.D x) = dm (mcode x) := fun x => by
    simp [FlatCat.osz, ol_gl]
  refine ⟨?_, ?_, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [hosz0]; exact heta
  · rw [hol0, M.fProgram_single, hosz0, ← hd0]; rw [hd0]; exact fmul_fid_left heta
  · rw [hoszx]; unfold nLc jLc; split_ifs with h
    · exact hjl a h
    · exact boxed_zero _ _
  · rw [ol_gl, M.fProgram_single, hoszx]; unfold nLc jLc; split_ifs with h
    · exact fmul_fid_left (hjl a h)
    · exact fmul_zero_right _ _ _ _
  · rintro X (rfl | ⟨a, rfl⟩)
    · exact lu_of_luId M hEx hE.kpos hb hE.act0 hE.act0 (Nat.zero_le _) her hec her' hec hlu0 hol0
    · show fmul _ _ _ _ (tensorEnc M.r (𝟙_ M.C) (gl M.R M.D a) 1 (nLc P L a) (s.mat A eta) (jLc P A L a)) =
        jLc P A L a
      unfold nLc jLc
      split_ifs with h
      · rw [show SymPlGH.Decision.Diagram.wsize (fun x => if P x then nLe L x else 0) (Word.letter a) =
            nLe L a by simp [SymPlGH.Decision.Diagram.wsize, h]]
        exact lu_of_luId M hEx hE.kpos hb hE.act0 (hE.act a h) (mcode_le a) her hec
          (by rw [M.dim_eq _ (mcode_le a)]; exact hE.j_rows a h)
          rfl (hlu a h) (ol_gl M a)
      · simp [tensorEnc, fkron_zero_right, fmul_zero_right]
  · rintro X (rfl | ⟨a, rfl⟩)
    · exact ru_of_ruId M hEx hE.kpos hb hE.act0 hE.act0 (Nat.zero_le _) her hec her' hec hru0 hol0
    · show fmul _ _ _ _ (tensorEnc M.r (gl M.R M.D a) (𝟙_ M.C) (nLc P L a) 1 (jLc P A L a) (s.mat A eta)) =
        jLc P A L a
      unfold nLc jLc
      split_ifs with h
      · rw [show SymPlGH.Decision.Diagram.wsize (fun x => if P x then nLe L x else 0) (Word.letter a) =
            nLe L a by simp [SymPlGH.Decision.Diagram.wsize, h]]
        exact ru_of_ruId M hEx hE.kpos hb hE.act0 (hE.act a h) (mcode_le a) her hec
          (by rw [M.dim_eq _ (mcode_le a)]; exact hE.j_rows a h)
          rfl (hru a h) (ol_gl M a)
      · simp [tensorEnc, fkron_zero_left, fmul_zero_right]

/-- On words of carrier letters the word encoding is the encoding with the encoding slots. -/
theorem wenc_carrier (eta : FM) : ∀ W : Word (s.Sym ⊕ s.Rem), (∀ x ∈ wlistL W, P x) →
    SymPlGH.Decision.Diagram.wsize (nLc P L) W = SymPlGH.Decision.Diagram.wsize (nLe L) W ∧
      wenc M.r (gl M.R M.D) (nLc P L) (jLc P A L) eta W = wenc M.r (gl M.R M.D) (nLe L) (jLe' A L) eta W
  | .empty, _ => ⟨rfl, rfl⟩
  | .letter x, h => by
    have hx := h x (by simp [wlistL])
    exact ⟨by simp [SymPlGH.Decision.Diagram.wsize, nLc, hx], by simp [wenc, jLc, hx]⟩
  | .tensor X Y, h => by
    obtain ⟨h1, h2⟩ := wenc_carrier eta X fun x hx => h x (by simp [wlistL, hx])
    obtain ⟨h3, h4⟩ := wenc_carrier eta Y fun x hx => h x (by simp [wlistL, hx])
    refine ⟨by simp [SymPlGH.Decision.Diagram.wsize, h1, h3], ?_⟩
    simp only [wenc, h1, h2, h3, h4]

end Model

end SymPlGH.Decision.Compile.Bal.RowsEnc
