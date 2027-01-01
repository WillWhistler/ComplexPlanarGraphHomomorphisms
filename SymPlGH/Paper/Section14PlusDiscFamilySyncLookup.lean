module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyReadOuter

/-! # Reading a moved letter entry by its absolute leaf base -/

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
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext g C


def LetterReadAt (C : CExpr P.R.signature) (E : List LetterEntry) (b o : ℕ) (k : LetterPart) : Prop :=
  ∃ e ∈ E, compressedBase C (e.1 ++ e.2.2.1) 0 = b ∧ e.2.2.2 = (o, k)

theorem LetterReadAt.of_under
    (hf : FamDiscAt Δ path D) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hu : UnderE q e E)
    (hb : compressedBase (𝐅 D) (q ++ (e.1 ++ e.2.2.1)) (compressedBase 𝐂 path 0) = b)
    (hk : e.2.2.2 = (o,k)) : LetterReadAt 𝐂 𝐄 b o k := by
  obtain ⟨e',he',hp,-,hk'⟩ := hu.trans hL
  have hc : compressedSub 𝐂 path = some (𝐅 D) := compressedSub_flatten (FamDiscAt.sub hf)
  refine ⟨e',he',?_,hk'.trans hk⟩
  rw [hp, List.append_assoc, compressedBase_append_at _ hc, hb]

variable (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
  (hap : 𝐄.Pairwise (CoverApart extCov))

include hext hap

theorem LetterReadAt.one {a z : ℕ}
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (h : LetterReadAt C 𝐄 b x.1 (.ext rotOneTag [x.2,a,z])) :
    𝐌 x = (b+a,z) := by
  obtain ⟨e',hm,hb,hk⟩ := h
  apply letterMapD'_eq_of_apart Cat K r leg cands ext g hext C hap hm
  simp only [letterAtEntry, hb, hk]
  exact hg _ _ _ _ _

theorem LetterReadAt.idents
    (h : LetterReadAt C 𝐄 b o (.idents ls lo hi))
    (hx : o ≤ x.1) (hi' : identsLetter ls (x.1 - o) x.2 = some j)
    (hw : winOK lo hi j = true) : 𝐌 x = (b+(j-lo),0) := by
  obtain ⟨e',hm,hb,hk⟩ := h
  apply letterMapD'_eq_of_apart Cat K r leg cands ext g hext C hap hm
  simp only [letterAtEntry, hb, hk, hx, ite_true, hi', Option.bind_some, hw]


end SymPlGH.Paper.Section14Record
