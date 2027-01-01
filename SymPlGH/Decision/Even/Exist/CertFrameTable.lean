module

public import SymPlGH.Decision.Even.Exist.CertFrameRead
public import SymPlGH.Decision.Even.Exist.WholeTable
public import SymPlGH.Decision.Even.Exist.BaseOne

/-!
# The table of an even certificate at its frame

Theorem 42.1, test 2 (the whole letters, field packets and bank letters are based
at one), at the frame of the certificate: the letters of the frame are whole letters of the replay table, with the
dimensions of their words. The Hadamard slot holds the block of the datum (`hadM`), the crossing slot the crossing of
the source one (`crossM`), and the passage slots the whole blocks of the passages of both strands and both
orientations (`passM`). At every assignment agreeing with these slots the whole letters fill the table
(`wholeFill_frame`), the Hadamard slot is complex Hadamard (`had_frame`), and the crossing slot is the crossing at the
source one, which is the crossing of the Hadamard slot (`sigma_frame`, `cross_frame`). The laws of the table without
the decoders hold at the roles without decoders (`roleLaws_noDec`), and with them the laws of the dual cubes and the
source-1 cubes (`baseLaws_noDec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace CertFrame

variable (E : EvenTableLetters D DL DR C) (wl : ℕ → Word)

/-- **The Hadamard slot**: the block of the datum in `ℂ`. -/
def hadM : FM := fun x y => E.K.complexEmbedding (natEntry E.H x y)

/-- **The crossing slot**: the crossing at the source one in `ℂ`. -/
def crossM : FM := fun r c => crossingC E 1 (r / q) (r % q) (c / q) (c % q)

/-- **The passage slot** of an oriented whole letter for a strand: the whole blocks of the passages. -/
def passM (x : ℕ) (sh o : Bool) : FM := fun r c =>
  wholeBlocks E.dim wl q (tableBlocksC E sh) (x, o) (r % q) (c / wholeDim E.dim wl x) (r / q)
    (c % wholeDim E.dim wl x)

variable (F : CertFrame)

/-- **The frame fits the table**: its colours are those of the table, its letters are whole letters chained at the
source one with the dimensions of their words. -/
structure TableFit : Prop where
  q_eq : F.q = q
  ldim : ∀ x < F.nL, F.ldim x = wholeDim E.dim wl x
  old : ∀ c, ∀ a ∈ wl c, a.1 ∈ E.oldLetters
  chain : ∀ x < F.nL, PathChain E.letterPath 1 (wl x)

/-- **The matrices of the table**: the Hadamard slot, the crossing slot and the passage slots. -/
structure TableMats (M : SlotName → FM) : Prop where
  had : M .had = hadM E
  cross : M .cross = crossM E
  pass : ∀ x sh o, M (.pass x sh o) = passM E wl x sh o

variable {E wl F} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM}

/-- Under the table fit the role dimension of a letter is its whole dimension. -/
theorem roles_dim_whole (TF : TableFit E wl F) {x : ℕ} (hx : x < F.nL) : F.roles.dim x = wholeDim E.dim wl x := by
  rw [F.roles_dim_of_lt hx, TF.ldim x hx]

/-- **The whole letters fill the table** at every assignment agreeing with the slots. -/
theorem wholeFill_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') :
    WholeFill E wl (F.parts.shapeWith ex) F.lay F.roles M' where
  P := by rw [lay_P, TF.q_eq]
  old := TF.old
  chain := fun x hx => TF.chain x (by rwa [length_letters] at hx)
  dim := fun x hx => F.roles_dim_whole TF (by rwa [length_letters] at hx)
  pass := by
    intro sh o x hx j i a b hj hi ha hb
    rw [length_letters] at hx
    have hd := F.roles_dim_whole TF hx
    rw [hd] at ha hb ⊢
    rw [F.roles_slot hx]
    have hq := TF.q_eq
    have hpos : 0 < q := by omega
    have hm := mem_pass (F := F) hx sh o
    rw [F.aug_pos_entry ex hag hm (by
        show a * q + j < F.roles.dim x * F.q
        rw [hd, hq]; nlinarith) (by
        show i * wholeDim E.dim wl x + b < F.q * F.roles.dim x
        rw [hd, hq]; nlinarith)]
    show M (.pass x sh o) _ _ = _
    rw [TM.pass, passM]
    have hd : 0 < wholeDim E.dim wl x := by omega
    congr 1
    · rw [Nat.add_comm (a * q), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    · rw [Nat.add_comm (i * wholeDim E.dim wl x), Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb, zero_add]
    · rw [Nat.add_comm (a * q), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
    · rw [Nat.add_comm (i * wholeDim E.dim wl x), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Under the table matrices and the agreement of assignments, the Hadamard slot of the frame holds
    the table entries. -/
theorem hslot_frame (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') {x y : ℕ}
    (hx : x < F.lay.P) (hy : y < F.lay.P) :
    (evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot x y = E.K.complexEmbedding (natEntry E.H x y) := by
  rw [roles_hslot, F.aug_pos_entry ex hag mem_had hx hy]
  show M .had x y = _
  rw [TM.had]
  rfl

/-- **A slot holding the block of the datum is complex Hadamard.** -/
theorem had_of_natEntry {n : ℕ} (hn : n = q) (G : FM)
    (hG : ∀ x y, x < n → y < n → G x y = E.K.complexEmbedding (natEntry E.H x y)) : (hadOf n G).IsHadamard := by
  subst hn
  have e : hadOf n G = Matrix.of fun i j => D.presentation.field.complexEmbedding (D.presentation.block i j) := by
    ext i j
    simp only [hadOf, Matrix.of_apply]
    rw [hG i j i.isLt j.isLt]
    simp [natEntry, EvenTableLetters.H, powerBlock, E.ι_emb]
  rw [e]
  exact C.hadamard

/-- **The Hadamard slot is complex Hadamard.** -/
theorem had_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') :
    (hadOf F.lay.P ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot)).IsHadamard :=
  had_of_natEntry (E := E) (by rw [lay_P, TF.q_eq]) _ fun _ _ hx hy => F.hslot_frame ex TM hag hx hy

/-- **The crossing slot is the crossing at the source one.** -/
theorem sigma_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') {f c y x : ℕ}
    (hf : f < q) (hc : c < q) (hy : y < q) (hx : x < q) :
    sigmaR (F.parts.shapeWith ex) F.lay M' F.roles 1 f c y x = crossingC E 1 f c y x := by
  have hq := TF.q_eq
  have hP : F.lay.P = q := by rw [lay_P, hq]
  unfold sigmaR
  rw [roles_crossSlot_one, hP, F.aug_pos_entry ex hag mem_cross (by show f * q + c < F.q * F.q; rw [hq]; nlinarith)
    (by show y * q + x < F.q * F.q; rw [hq]; nlinarith)]
  show M .cross _ _ = _
  rw [TM.cross, crossM]
  have hpos : 0 < q := by omega
  rw [Nat.add_comm (f * q), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, zero_add,
    Nat.add_comm (y * q), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- The crossing of the Hadamard slot is the crossing of the block of the datum. -/
theorem crossEntry_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M')
    (f c y x : ℕ) :
    crossingEntry (hadOf F.lay.P ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot)) f c y x =
      E.K.complexEmbedding (crossingEntry E.H f c y x) := by
  have hP : F.lay.P = q := by rw [lay_P, TF.q_eq]
  have hn : ∀ a b, natEntry (hadOf F.lay.P ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot)) a b =
      E.K.complexEmbedding (natEntry E.H a b) := by
    intro a b
    by_cases h : a < F.lay.P ∧ b < F.lay.P
    · have e1 : natEntry (hadOf F.lay.P ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot)) a b =
          (evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot a b := by
        simp [natEntry, h, hadOf]
      rw [e1, F.hslot_frame ex TM hag h.1 h.2]
    · have h' : ¬ (a < q ∧ b < q) := by rw [← hP]; exact h
      simp [natEntry, h, h']
  simp only [crossingEntry, hn, map_mul, map_inv₀, map_natCast, E.star_emb, hP]

/-- **The crossing slot is the crossing of the Hadamard slot**, at the colours. -/
theorem cross_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') {f c y x : ℕ}
    (hf : f < F.lay.P) (hc : c < F.lay.P) (hy : y < F.lay.P) (hx : x < F.lay.P) :
    sigmaR (F.parts.shapeWith ex) F.lay M' F.roles 1 f c y x =
      crossingEntry (hadOf F.lay.P ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot)) f c y x := by
  have hP : F.lay.P = q := by rw [lay_P, TF.q_eq]
  rw [hP] at hf hc hy hx
  rw [F.sigma_frame ex TF TM hag hf hc hy hx, F.crossEntry_frame ex TF TM hag]
  rfl

/-- The roles of the table without decoders. -/
def rolesNoDec : EvenRoles := (F.roles.1, F.roles.2.1, F.roles.2.2.1, F.roles.2.2.2.1, [], [])

/-- **The laws of the table at the roles without decoders.** -/
theorem roleLaws_noDec (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') :
    RoleLaws (F.parts.shapeWith ex) F.lay M' F.rolesNoDec := by
  have W := F.wholeFill_frame ex TF TM hag
  have W' : WholeFill E wl (F.parts.shapeWith ex) F.lay F.rolesNoDec M' := ⟨W.P, W.old, W.chain, W.dim, W.pass⟩
  refine roleLaws_of_whole E wl W' (fun x hx => ?_) (F.had_frame ex TF TM hag) (fun f c y x hf hc hy hx =>
    F.cross_frame ex TF TM hag hf hc hy hx) (fun f c y x hf hc hy hx => ?_) rfl (fun D' hD => ?_)
  · exact F.rolePath_eq (by rwa [show F.rolesNoDec.letters = F.roles.letters from rfl, length_letters] at hx)
  · exact F.sigma_frame ex TF TM hag hf hc hy hx
  · exact absurd hD List.not_mem_nil

/-- **The laws of the dual cubes and the source-1 cubes at the roles without decoders.** -/
theorem baseLaws_noDec (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') :
    BaseLaws (F.parts.shapeWith ex) F.lay F.rolesNoDec M' :=
  base_one (F.roleLaws_noDec ex TF TM hag)
    (fun x hx => F.rolePath_eq (by rwa [show F.rolesNoDec.letters = F.roles.letters from rfl, length_letters] at hx))
    (fun D' hD => absurd hD List.not_mem_nil)

end CertFrame

end SymPlGH.Decision.Even.Exist
