module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscFamilyInsDisc

/-!
# The terminal list of bends suffices for an arbitrary insertion history
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record

section Parts
variable {W A : Type} (K : Kinds W A)

mutual
/-- Insertion keeps every previous atom, and adds its own cup. -/
theorem parts_insertCup_iff : ∀ (Δ : Disc W A) (n : ℕ) (Xw : List W) (a : A),
    a ∈ (Disc.term K (Δ.insertCup K n Xw)).parts ↔ a ∈ (Disc.term K Δ).parts ∨ a = K.cup Xw
  | .local p lam b, n, Xw, a => by
      have ih := parts_body_insertCup_iff b n Xw a
      simp only [Disc.insertCup]
      split_ifs <;> cases lam <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .wrap p Y chi d, n, Xw, a => by
      have ih := parts_insertCup_iff d (n - Y.length) Xw a
      simp only [Disc.insertCup]
      split_ifs <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .bend Y, n, Xw, a => by
      simp only [Disc.insertCup]
      split_ifs <;> simp_all [Disc.term, Body.term, Term.parts]
      tauto
  | .pairing d L Y R pp, n, Xw, a => by
      have ih := parts_insertCup_iff d n Xw a
      have ih' := parts_insertCup_iff d (n + 2 * Y.length) Xw a
      simp only [Disc.insertCup]
      split_ifs <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .bendFront q d Y, n, Xw, a => by
      have ih := parts_insertCup_iff d n Xw a
      simp only [Disc.insertCup]
      split_ifs <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto

/-- The parts of a construction (C1) with a cup placed in its front are its parts and the cup. -/
theorem parts_body_insertCup_iff : ∀ (b : Body W A) (n : ℕ) (Xw : List W) (a : A),
    a ∈ (Body.term K (b.insertCup K n Xw)).parts ↔ a ∈ (Body.term K b).parts ∨ a = K.cup Xw
  | .nil, n, Xw, a => by simp_all [Body.insertCup, Body.term, Disc.term, Term.parts]
  | .disc d r, n, Xw, a => by
      have ih := parts_insertCup_iff d n Xw a
      have ih' := parts_body_insertCup_iff r (n - (Disc.front K d).length) Xw a
      simp only [Body.insertCup]
      split_ifs <;> simp_all [Body.term, Term.parts] <;> tauto
  | .leg w r, n, Xw, a => by
      have ih := parts_body_insertCup_iff r (n - w.length) Xw a
      simp only [Body.insertCup]
      split_ifs <;> simp_all [Body.term, Disc.term, Term.parts]
      tauto
end

end Parts

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
    {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐃" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐂" w:arg => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)


local notation "𝐇" => InsAgree T code act P.X 𝐖
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝔹" => Body Letter (Section14Composite.Piece P)
local notation "𝐁" b:arg => flatten Cat ws (Body.term 𝐊 b)

variable (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {X : Word}


variable {σ : ℕ → ℕ} {Δ F : 𝔻} {b B : 𝔹}

theorem DiscIns.bends_prev (n : ℕ) (h : BendsListed Cat ((Δ.insertCup 𝐊 n X).term 𝐊)) :
    BendsListed Cat (Δ.term 𝐊) ∧ Cat.Listed X := by
  refine ⟨fun a ha => h a ((parts_insertCup_iff 𝐊 Δ n X a).mpr (.inl ha)), ?_⟩
  exact fun a ha => h ((𝐊).cup X) ((parts_insertCup_iff 𝐊 Δ n X _).mpr (.inr rfl)) rfl a
    (List.mem_append_left _ ha)

theorem BodyIns.bends_prev (n : ℕ) (h : BendsListed Cat ((b.insertCup 𝐊 n X).term 𝐊)) :
    BendsListed Cat (b.term 𝐊) ∧ Cat.Listed X := by
  refine ⟨fun a ha => h a ((parts_body_insertCup_iff 𝐊 b n X a).mpr (.inl ha)), ?_⟩
  exact fun a ha => h ((𝐊).cup X) ((parts_body_insertCup_iff 𝐊 b n X _).mpr (.inr rfl)) rfl a
    (List.mem_append_left _ ha)

include hact hone hσ

theorem DiscIns.agree (hi : DiscIns 𝐊 Δ F σ) (h : BendsListed Cat (F.term 𝐊)) :
    𝐇 (𝐃 Δ) (𝐃 F) := by
  induction hi with
  | refl => exact InsAgree.refl _
  | cup n Y _ ih =>
    obtain ⟨hb, hy⟩ := DiscIns.bends_prev n h
    exact (ih hb).trans (InsAgree.discInsert Cat ws hact hone hσ hy _ n hb)

theorem BodyIns.agree (hi : BodyIns 𝐊 b B σ) (h : BendsListed Cat (B.term 𝐊)) :
    𝐇 (𝐁 b) (𝐁 B) := by
  induction hi with
  | refl => exact InsAgree.refl _
  | cup n Y _ ih =>
    obtain ⟨hb, hy⟩ := BodyIns.bends_prev n h
    exact (ih hb).trans (InsAgree.bodyInsert Cat ws hact hone hσ hy _ n hb)

end SymPlGH.Paper.Section14Composite
