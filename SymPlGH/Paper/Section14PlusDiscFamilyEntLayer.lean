module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSideT
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSrcMarks

/-! # Typed marks on the two sides of a rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop}
    {pI : ℕ → ℕ → α} {sI : ℕ → α} {D : List (ℕ × Bool)}
    {o : ℕ} {l : H} {s : Option (ℕ × ℕ)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (List.map P.X.letterOf (Cat.pws ws ps))
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐩𝐦" => EntPortMarks Cat ws T R pI
local notation "𝐬𝐦" => EntCurrMarks Cat ws T R sI

private theorem entLayer_side (h : EntBankLaws Cat T) (hq : ∀ q ∈ D, q.1 < Cat.n1 ws)
    (hne : D ≠ []) (hd : ∀ y a, R y a → R y (RT.dual a)) (hp : 𝐩𝐦 D 0 l)
    (hs : ∀ N M, s = some (N,M) → N = Cat.trF ws D M ∧ Cat.bank M ∧ 𝐬𝐦 D M 0 l) :
    𝐨 (sideEO Cat ws D s) = 𝐩𝐞 D ∧
    ∀ b, 𝐦 (sideImgO Cat ws pI sI D b s) (sideEO Cat ws D s) b l := by
  rcases s with _ | ⟨N,M⟩
  · exact ⟨entOut_idPorts Cat ws T D, fun _ => entMarks_idPorts hp⟩
  · obtain ⟨rfl, hM, hm⟩ := hs _ _ rfl
    exact ⟨entOut_sideTE h hM hne, fun _ => entMarks_sideTE h hq hM hne hd hp hm⟩

private theorem entLayer_src (h : EntBankLaws Cat T) (hd : ∀ y a, R y a → R y (RT.dual a))
    (hs : ∀ N M, s = some (N,M) → N = Cat.trF ws D M ∧ Cat.bank M ∧ 𝐬𝐦 D M 0 l) :
    𝐦 (fun _ => sI 0) (Cat.idPorts ws (srcPortsO Cat ws s)) o (permLift (𝐩𝐞 D) l) := by
  rcases s with _ | ⟨N,M⟩
  · exact entMarks_empty
  · obtain ⟨rfl, hM, hm⟩ := hs _ _ rfl
    have h0 := hm 0 (Nat.zero_le _)
    rw [List.drop_zero] at h0
    exact entMarks_curId h (h.trF D hM) hd h0 true

private theorem entLayer_tgt (h : EntBankLaws Cat T) (hd : ∀ y a, R y a → R y (RT.dual a))
    (hs : ∀ N M, s = some (N,M) → N = Cat.trF ws D M ∧ Cat.bank M ∧ 𝐬𝐦 D M 0 l) :
    𝐨 (Cat.idPorts ws (tgtPortsO Cat ws s)) = 1 ∧
    ∀ b, 𝐦 (fun _ => sI D.length) (Cat.idPorts ws (tgtPortsO Cat ws s)) b l := by
  rcases s with _ | ⟨N,M⟩
  · exact ⟨entOut_empty Cat ws T, fun _ => entMarks_empty⟩
  · obtain ⟨-, hM, hm⟩ := hs _ _ rfl
    have hn : R (sI D.length) (T.lo l (P.X.letterOf (M, false))) := by
      simpa only [Nat.zero_add, List.drop_length, PlusCatalogue.pws, List.flatMap_nil,
        List.map_nil, wordPerm_nil, permLift, inv_one, one_mul, PlusCatalogue.trF] using hm D.length le_rfl
    exact ⟨entOut_curId h hM true, fun _ => entMarks_curId h hM hd hn true⟩

/-- The source and target current slots and the two side maps all respect the layer image. -/
theorem entMarks_layer (h : EntBankLaws Cat T) (hq : ∀ q ∈ D, q.1 < Cat.n1 ws) (hne : D ≠ [])
    (hd : ∀ y a, R y a → R y (RT.dual a)) {sR sL : Option (ℕ × ℕ)} {sIR sIL : ℕ → α}
    (hp : 𝐩𝐦 D 0 l)
    (hr : ∀ N M, sR = some (N,M) → N = Cat.trF ws D M ∧ Cat.bank M ∧ EntCurrMarks Cat ws T R sIR D M 0 l)
    (hl : ∀ N M, sL = some (N,M) → N = Cat.trF ws D M ∧ Cat.bank M ∧ EntCurrMarks Cat ws T R sIL D M 0 l) :
    𝐦 (layerImg Cat ws pI sIR sIL D sR sL o) (layerE Cat ws D sR sL) o l := by
  obtain ⟨hL, mL⟩ := entLayer_side h hq hne hd hp hl
  have mR := (entLayer_side h hq hne hd hp hr).2
  obtain ⟨hT, mT⟩ := entLayer_tgt h hd hl
  unfold layerE
  apply EntMarks.comp
  · apply EntMarks.tensor
    · rw [hL]
      refine (entLayer_src h hd hr).congr ?_
      intro x _ hx
      rw [layerImg, ite_eq_left hx]
    · refine (mL _).congr ?_
      intro x hx hy
      rw [layerImg, ite_eq_right (Nat.not_lt.mpr hx), lc_tensor, ← Nat.add_assoc,
        ite_eq_left hy]
  · apply EntMarks.tensor
    · rw [hT, permLift, inv_one, one_mul]
      refine (mR _).congr ?_
      intro x hx hy
      rw [layerImg, ite_eq_right (by rw [lc_tensor] at hx; omega),
        ite_eq_right (Nat.not_lt.mpr hx), ite_eq_left hy]
    · refine (mT _).congr ?_
      intro x hx _
      rw [layerImg, ite_eq_right (by rw [lc_tensor] at hx; omega),
        ite_eq_right (by omega), ite_eq_right (Nat.not_lt.mpr hx)]


end SymPlGH.Paper.Section14Record
