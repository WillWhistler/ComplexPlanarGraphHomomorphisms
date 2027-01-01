module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotPair
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover

/-!
# Reading the identities of the final pairing and the left arms of a rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {pos q : List Step} {w : Word} {oT oD n : ℕ} {cD f' : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD


variable {qs rs ts : List (ℕ × Bool)} {F : CExpr P.R.signature}

local notation "𝐃" => CExpr.comp F (.tensor (Cat.idPorts r.program [])
    (.tensor (Cat.capPorts r.program qs) (Cat.idPorts r.program rs)))
local notation "𝐨" => oD + leafCount F + 1

/-- Recover the final identity entry using the whole front of the pairing. -/
theorem rotThird_front
    (hd : compressedSub cD (pos ++ q) = some 𝐃)
    (ho : compressedBase cD (pos ++ q) 0 = oD)
    (hr : ∀ r' ∈ rs, (portWordAt 𝐖 r').length = 1)
    (ht : rs.length = (portLens 𝐖 ts).sum)
    {x : ℕ × ℕ} {j : ℕ} (hx : oT ≤ x.1)
    (hj : identsLetter (portLens 𝐖 ts) (x.1 - oT) x.2 = some j) :
    letterAtEntry 𝐖 cD extMap (pos, w, q, oT, LetterPart.front (portLens 𝐖 ts) 0 0 none) x =
      some (𝐨 + leafCount (Cat.capPorts r.program qs) + j, 0) := by
  have hlt := (identsLetter_bounds hj).2
  rw [← ht] at hlt
  have ha := rotPair_tgt F oD qs hr j hlt
  rw [List.getElem?_map] at ha
  simpa [letterAtEntry, hx, hj, hd, ho, winOK] using ha

variable (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))

include hext hap in
theorem letterMapD'_rot_front
    (he : (pos, w, q, oT, LetterPart.front (portLens 𝐖 ts) 0 0 none) ∈ 𝐄)
    (hd : compressedSub cD (pos ++ q) = some 𝐃)
    (ho : compressedBase cD (pos ++ q) 0 = oD)
    (hr : ∀ r' ∈ rs, (portWordAt 𝐖 r').length = 1)
    (ht : rs.length = (portLens 𝐖 ts).sum)
    {x : ℕ × ℕ} {j : ℕ} (hx : oT ≤ x.1)
    (hj : identsLetter (portLens 𝐖 ts) (x.1 - oT) x.2 = some j) :
    𝐌 x = (𝐨 + leafCount (Cat.capPorts r.program qs) + j, 0) :=
  letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he
    (rotThird_front hd ho hr ht hx hj)

include hext hap in
theorem letterMapD'_rot_left {ls : List ℕ} {lo hi : ℕ}
    (he : (pos, w, q, oT, LetterPart.idents ls lo (some hi)) ∈ 𝐄)
    (ho : compressedBase cD (pos ++ q) 0 = oD)
    {x : ℕ × ℕ} {j : ℕ} (hx : oT ≤ x.1)
    (hj : identsLetter ls (x.1 - oT) x.2 = some j)
    (hl : lo ≤ j) (hu : j < hi) :
    𝐌 x = (oD + (j - lo), 0) :=
  letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he (by
    simp [letterAtEntry, hx, hj, winOK, hl, hu, ho])

end SymPlGH.Paper.Section14Record
