module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncKey
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRead
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds

/-! # Reads and bounds at the last identity of an inserted rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {D Δ : Disc Letter (Section14Composite.Piece P)} {path q : List Step}
  {E : List LetterEntry} {b : ℕ} {e : LetterEntry} {k : LetterPart} {C : CExpr P.R.signature} {ls : List ℕ} {o off lo j : ℕ}
  {hi : Option ℕ} {x : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" a:arg => flatten Cat r.program (Disc.term (𝐊) a)
local notation "𝐂" => (𝐅 Δ)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext g 𝐂



variable {dJ G a : Disc Letter (Section14Composite.Piece P)} {Y R R' w X : Word}
  {pp : Section14Composite.Piece P} {chi : Term Letter (Section14Composite.Piece P)}
  {E₀ : List LetterEntry} {σ : ℕ → ℕ} {i : ℕ}


variable {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ : List Item} {rest : List (ℕ × Bool)} {oCq oP₁ oQ oP oZ oR' : ℕ}
  {U : ℕ × ℕ → Prop}

local notation "𝐩" => Cat.ports r.program c₁
local notation "𝐥" => cupGroupLens (𝐖) (dualPorts 𝐩)
local notation "𝐧" => (portLens (𝐖) 𝐩).sum
local notation "𝐆" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ
local notation "𝐃" => Disc.pairing G [] Y R' pp
local notation "𝐃₀" => Disc.pairing 𝐆 [] Y (Cat.pws r.program rest ++ Cat.pws r.program 𝐩) pp
local notation "𝐨" => compressedBase 𝐂 path 0
local notation "𝐢" => DiscInnerE (𝐊) isDiscL splitAtL cutAtL (𝐃₀) E₀ (𝐃) E σ
local notation "𝐑" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩) 𝐩 rest oCq oP₁ oQ oP oZ oR'
local notation "𝐭" j:arg => rotWrapPath oR oL ss (lensSplit 𝐥 j).1
local notation "𝐁" j:arg => rotCupKey oR oL ss 𝐥 j
local notation "𝐪" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩)


local notation "𝐋" => portLens (𝐖) (rest ++ 𝐩)
local notation "𝐬" => Section14Composite.leafPorts Cat r.program R'

/-- The final identity list and both of its side conditions. -/
theorem rotReads_front
    (h : 𝐢) (hf : FamDiscAt Δ path (𝐃)) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : Δ.Valid (𝐊)) (hd : PartsDen Cat r.program (Δ.term (𝐊)))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hsub : ∀ e ∈ 𝐑, e ∈ E₀) :
    (∀ (x : ℕ × ℕ) j, oR' ≤ x.1 → identsLetter 𝐋 (x.1 - oR') x.2 = some j → U x →
      ((runTgt (𝐖) (𝐅 (𝐃)) 𝐨)[σ j]?).map Prod.fst = some (𝐌 x)) ∧
    (∀ a ∈ 𝐬, (portWordAt (𝐖) a).length = 1) ∧
    (∀ j < 𝐋.sum, σ j < 𝐬.length) := by
  have heq : 𝐋.sum = ((𝐃₀).front (𝐊)).length := by
    rw [portLens_sum]
    simp [Disc.front, PlusCatalogue.portsWord, PlusCatalogue.pws]
  refine ⟨?_,?_,?_⟩
  · intro x j hx hj _
    have hmem : partL [] oR' (.front 𝐋 0 0 none) ∈ E₀ := by
      apply hsub
      simp only [rotPortEntries, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have hlt : 0 + j < ((𝐃₀).front (𝐊)).length := by
      rw [Nat.zero_add, ← heq]
      exact (identsLetter_bounds hj).2
    have hh := letterMapD'_front_ins hext hap hv hd hf h.toE hL hmem hx hj (by simp [winOK]) hlt
    rwa [Nat.zero_add] at hh
  · apply bandIds_single
    apply (hf.partsDen hd).2
    simp [Disc.term, Term.idents]
  · intro j hj
    rw [heq] at hj
    simpa only [Disc.front, List.nil_append, Section14Composite.leafPorts, List.length_map] using
      (h.toE.toAt.slot hj).1

end SymPlGH.Paper.Section14Record
