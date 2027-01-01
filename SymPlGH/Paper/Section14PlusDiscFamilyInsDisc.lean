module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsJoin
public import SymPlGH.Paper.Section14PlusDiscFamilyInsLeg
public import SymPlGH.Paper.Section14PlusDiscFamilyInsBend
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPair

/-!
# The input, top, and source moves through an insertion into any disc or body
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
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

include hact hone hσ in
theorem InsAgree.addFirst (f : CExpr P.R.signature) :
    𝐇 f (.tensor (𝐂 X) (.tensor f (𝐈 []))) := by
  obtain ⟨hi, ho⟩ := ins_id_empty Cat ws T
  obtain ⟨hv, hf, -⟩ := ins_id_plain Cat ws T []
  obtain ⟨ci, co, cv, cf⟩ := ins_cup_plain Cat ws T hσ X
  exact (InsAgree.unitR hact hone hi ho hv hf).trans (InsAgree.unitL hact hone ci co cv cf)

include hact hone hσ in
theorem InsAgree.addLast (f : CExpr P.R.signature) :
    𝐇 f (.tensor f (.tensor (𝐂 X) (𝐈 []))) := by
  obtain ⟨hi, ho⟩ := ins_id_empty Cat ws T
  obtain ⟨hv, hf, -⟩ := ins_id_plain Cat ws T []
  obtain ⟨ci, co, cv, cf⟩ := ins_cup_plain Cat ws T hσ X
  exact (InsAgree.unitR hact hone hi ho hv hf).trans
    ((InsAgree.refl f).tensor (InsAgree.unitL hact hone ci co cv cf))

/-- Only a bend that is opened to a wrap needs the original string listed. -/
def BendsListed (t : Term Letter (Section14Composite.Piece P)) : Prop :=
  ∀ a ∈ t.parts, a.kind = .bend → Cat.Listed a.tgt

theorem BendsListed.of_targets {t : Term Letter (Section14Composite.Piece P)}
    (ht : ∀ a ∈ t.parts, Cat.Listed a.tgt) : BendsListed Cat t := fun a ha _ => ht a ha

variable (hX : Cat.Listed X)
include hact hone hσ hX
mutual
theorem InsAgree.discInsert :
    ∀ (Δ : 𝔻) (n : ℕ), BendsListed Cat (Δ.term 𝐊) →
      𝐇 (𝐃 Δ) (𝐃 (Δ.insertCup 𝐊 n X))
  | .local p lam b, n, hb => by
      rw [Disc.insertCup]
      split
      · exact InsAgree.addFirst Cat ws hact hone hσ _
      split
      · exact InsAgree.addLast Cat ws hact hone hσ _
      cases lam with
      | none => exact InsAgree.bodyInsert b n hb
      | some a =>
        have h : BendsListed Cat (b.term 𝐊) := fun z hz => hb z (List.mem_append_right _ hz)
        exact (InsAgree.refl _).comp (InsAgree.bodyInsert b n h)
  | .wrap p Y chi Δ, n, hb => by
      rw [Disc.insertCup]
      split
      · exact InsAgree.addFirst Cat ws hact hone hσ _
      split
      · exact InsAgree.addLast Cat ws hact hone hσ _
      have h : BendsListed Cat (Δ.term 𝐊) := by
        intro z hz
        apply hb z
        simp only [Disc.term, Term.parts, List.mem_append]
        exact .inr (.inr (.inr (.inl hz)))
      have ih := InsAgree.discInsert Δ (n - Y.length) h
      exact (InsAgree.refl _).comp ((InsAgree.refl _).comp
        ((InsAgree.refl _).tensor (ih.tensor (.refl _))))
  | .bend Y, n, hb => by
      rw [Disc.insertCup]
      split
      · exact InsAgree.addFirst Cat ws hact hone hσ _
      split
      · exact InsAgree.addLast Cat ws hact hone hσ _
      have hy : Cat.Listed Y := fun a ha =>
        hb ((𝐊).cup Y) (List.mem_singleton_self _) rfl a (List.mem_append_left _ ha)
      exact InsAgree.bend Cat ws hact hσ hy hX
  | .pairing Δ L V R pp, n, hb => by
      rw [Disc.insertCup]
      split
      · exact InsAgree.addFirst Cat ws hact hone hσ _
      split
      · exact InsAgree.addLast Cat ws hact hone hσ _
      have h : BendsListed Cat (Δ.term 𝐊) := fun z hz => hb z (List.mem_append_left _ hz)
      split
      · exact (InsAgree.discInsert Δ n h).discPairLeft hact hσ hX L V R pp n
      · exact (InsAgree.discInsert Δ (n + 2 * V.length) h).discPairRight hact hσ hX L V R pp (n - L.length)
  | .bendFront q Δ Y, n, hb => by
      rw [Disc.insertCup]
      split
      · exact InsAgree.addFirst Cat ws hact hone hσ _
      split
      · exact InsAgree.addLast Cat ws hact hone hσ _
      have h : BendsListed Cat (Δ.term 𝐊) :=
        fun z hz => hb z (List.mem_append_right _ (List.mem_append_left _ hz))
      exact (InsAgree.refl _).comp ((InsAgree.discInsert Δ n h).tensor (.refl _))

theorem InsAgree.bodyInsert :
    ∀ (b : 𝔹) (n : ℕ), BendsListed Cat (b.term 𝐊) →
      𝐇 (𝐁 b) (𝐁 (b.insertCup 𝐊 n X))
  | .nil, _, _ => by
      obtain ⟨ci, co, cv, cf⟩ := ins_cup_plain Cat ws T hσ X
      exact InsAgree.unitL hact hone ci co cv cf
  | .disc Δ b, n, hb => by
      rw [Body.insertCup]
      split
      · exact (InsAgree.discInsert Δ n (fun z hz => hb z (List.mem_append_left _ hz))).tensor (.refl _)
      · exact (InsAgree.refl _).tensor (InsAgree.bodyInsert b _ (fun z hz => hb z (List.mem_append_right _ hz)))
  | .leg w b, n, hb => by
      rw [Body.insertCup]
      split
      · exact InsAgree.legAt Cat ws hact hone hσ hX w n (𝐁 b)
      · exact (InsAgree.refl _).tensor (InsAgree.bodyInsert b _ (fun z hz => hb z (List.mem_append_right _ hz)))
end

end SymPlGH.Paper.Section14Record
