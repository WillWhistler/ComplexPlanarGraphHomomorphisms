module

public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilySurfEntry
public import SymPlGH.Paper.Section14PlusDiscFamilyReadOuter

/-! # Reading an original front entry at the final target after all the later placements -/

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
  {d F Δ : Disc Letter (Section14Composite.Piece P)} {path : List Step} {σ : ℕ → ℕ}
  {E E' : List LetterEntry} {w : Word} {ls : List ℕ} {o off lo j : ℕ}
  {hi : Option ℕ} {x : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" a:arg => flatten Cat r.program (Disc.term (𝐊) a)
local notation "𝐂" => (𝐅 Δ)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext g 𝐂

/-- Read the original front entry against the actual target, using the
    occurrence of the family disc specified by the joint history. -/
theorem letterMapD'_front_ins
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hv : Δ.Valid (𝐊)) (hd : PartsDen Cat r.program (Δ.term (𝐊)))
    (hF : FamDiscAt Δ path F)
    (hins : DiscInsE (𝐊) isDiscL splitAtL cutAtL d E F E' σ)
    (hL : ∀ e ∈ E', ∃ e' ∈ 𝐄, e'.1 ++ e'.2.2.1 = path ++ (e.1 ++ e.2.2.1) ∧
      e'.2.1 = e.2.1 ∧ e'.2.2.2 = e.2.2.2)
    (he : ([], w, [], o, LetterPart.front ls off lo hi) ∈ E)
    (hx : o ≤ x.1) (hi' : identsLetter ls (x.1 - o) x.2 = some j)
    (hw : winOK lo hi j = true) (hj : off + j < (d.front (𝐊)).length) :
    ((runTgt (𝐖) (𝐅 F) (compressedBase 𝐂 path 0))[σ (off + j)]?).map Prod.fst = some (𝐌 x) := by
  obtain ⟨p, q, t, l, u, hm, hwin, hs⟩ := hins.front he hw hj
  obtain ⟨e', he', hp, -, hk⟩ := hL _ hm
  have heq := hs.letterAtEntry hF hv hd hp hk hx hi' hwin g
  have hlt : σ (off + j) < (runTgt (𝐖) (𝐅 F) (compressedBase 𝐂 path 0)).length := by
    rw [hF.front_length hv hd]; exact hs.bound
  rw [List.getElem?_eq_getElem hlt, Option.map_some] at heq ⊢
  exact congrArg some (letterMapD'_eq_of_apart Cat K r leg cands ext g hext 𝐂 hap he' heq).symm

end SymPlGH.Paper.Section14Record
