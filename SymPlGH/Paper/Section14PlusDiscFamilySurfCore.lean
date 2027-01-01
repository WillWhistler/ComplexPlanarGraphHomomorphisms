module

public import SymPlGH.Paper.Section14PlusDiscFamilySurfRead
public import SymPlGH.Paper.Section14PlusDiscNodeDec
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSeg

/-! # Reading a front entry in the inner disc after removing end cups -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} {K : Kinds W A} {G F : Disc W A} {Wp : List Step} {s : ℕ → ℕ}

/-- Cups on the left translate every slot by the length of their front. -/
theorem EndWrap.seg (hW : EndWrap K G F Wp s) :
    ∃ i, FrontSeg K F Wp G i ∧ ∀ j, s j = i + j := by
  induction hW with
  | refl => exact ⟨0, .self _, fun j => (Nat.zero_add j).symm⟩
  | left p C _ _ ih =>
    obtain ⟨i, h, hs⟩ := ih
    exact ⟨_, .right p C h, fun j => by simp only [hs j, Nat.add_assoc]⟩
  | right p C _ _ ih =>
    obtain ⟨i, h, hs⟩ := ih
    exact ⟨i, .left p C h, hs⟩

theorem EndWrap.fam (hW : EndWrap K G F Wp s) : FamDiscAt F Wp G := by
  obtain ⟨_,h,_⟩ := hW.seg
  exact h.fam

theorem EndWrap.surf (hW : EndWrap K G F Wp s) :
    ∀ j < (G.front K).length, SurfAt K F Wp j (s j) := by
  induction hW with
  | refl => exact fun j hj => .root _ _ hj
  | left p C _ _ ih => exact fun j hj => .right p C (ih j hj)
  | right p C _ _ ih => exact fun j hj => .left p C (ih j hj)

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {G F : Disc Letter (Piece P)} {Wp : List Step} {s : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" a:arg => flatten Cat ws (Disc.term (𝐊) a)

theorem EndWrap.get (hW : EndWrap (𝐊) G F Wp s)
    (hv : F.Valid (𝐊)) (hd : PartsDen Cat ws (F.term (𝐊))) (o j : ℕ) (hj : j < (G.front (𝐊)).length) :
    (runTgt (𝐖) (𝐅 F) o)[s j]? =
      (runTgt (𝐖) (𝐅 G) (compressedBase (𝐅 F) Wp o))[j]? := by
  have hsub : compressedSub (𝐅 F) Wp = some (𝐅 G) := compressedSub_flatten (FamDiscAt.sub hW.fam)
  rw [← (hW.surf j hj).run hv hd o, hsub, Option.bind_some]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {d F G Δ : Disc Letter (Section14Composite.Piece P)} {path Wp : List Step} {σ s : ℕ → ℕ}
  {E E' : List LetterEntry} {w : Word} {ls : List ℕ} {o off lo j k : ℕ}
  {hi : Option ℕ} {x : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" a:arg => flatten Cat r.program (Disc.term (𝐊) a)
local notation "𝐂" => (𝐅 Δ)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext g 𝐂

/-- Reading through the history at an old slot gives the corresponding
letter of the inner disc at its actual leaf in the flattened root. -/
theorem letterMapD'_front_core
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hv : Δ.Valid (𝐊)) (hd : PartsDen Cat r.program (Δ.term (𝐊)))
    (hF : FamDiscAt Δ path F)
    (hins : DiscInsE (𝐊) isDiscL splitAtL cutAtL d E F E' σ)
    (hL : ∀ e ∈ E', ∃ e' ∈ 𝐄, e'.1 ++ e'.2.2.1 = path ++ (e.1 ++ e.2.2.1) ∧
      e'.2.1 = e.2.1 ∧ e'.2.2.2 = e.2.2.2)
    (he : ([], w, [], o, LetterPart.front ls off lo hi) ∈ E)
    (hx : o ≤ x.1) (hi' : identsLetter ls (x.1 - o) x.2 = some j)
    (hw : winOK lo hi j = true) (hj : off + j < (d.front (𝐊)).length)
    (hW : EndWrap (𝐊) G F Wp s) (hσ : σ (off + j) = s k) (hk : k < (G.front (𝐊)).length) :
    ((runTgt (𝐖) (𝐅 G) (compressedBase (𝐅 F) Wp (compressedBase 𝐂 path 0)))[k]?).map Prod.fst =
      some (𝐌 x) := by
  rw [← hW.get (hF.valid hv) (hF.partsDen hd) _ k hk, ← hσ]
  exact letterMapD'_front_ins hext hap hv hd hF hins hL he hx hi' hw hj


end SymPlGH.Paper.Section14Record
