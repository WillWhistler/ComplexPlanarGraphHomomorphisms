module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncLookup
public import SymPlGH.Paper.Section14PlusDiscFamilySyncEntry
public import SymPlGH.Paper.Section14PlusDiscFamilyReadOuter

/-! # Actual base of an entry in a wrap or at the final pairing -/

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



variable {G₀ G a : Disc Letter (Section14Composite.Piece P)} {Y R R' w X : Word}
  {pp : Section14Composite.Piece P} {chi : Term Letter (Section14Composite.Piece P)}
  {E₀ : List LetterEntry} {σ : ℕ → ℕ} {i : ℕ}

local notation "𝐃" => Disc.pairing G [] Y R' pp
local notation "𝐃₀" => Disc.pairing G₀ [] Y R pp
local notation "𝐨" => compressedBase 𝐂 path 0
local notation "𝐢" => DiscInnerE (𝐊) isDiscL splitAtL cutAtL (𝐃₀) E₀ (𝐃) E σ

variable (h : 𝐢) (hf : FamDiscAt Δ path (𝐃)) (hL : ∀ e ∈ E, UnderE path e 𝐄)

include h hf hL

theorem LetterReadAt.cap (he : UnderE [] (partL [.compR,.tens_r,.tens_l] o k) E₀) :
    LetterReadAt 𝐂 𝐄 (𝐨 + leafCount (𝐅 G) + 1) o k := by
  have hm := h.cap_entry he rfl
  apply LetterReadAt.of_under hf hL hm _ rfl
  simp only [partL, Disc.term, flatten, List.nil_append, compressedBase]
  rfl

theorem LetterReadAt.edge {p₀ : List Step}
    (hv : (𝐃₀).Valid (𝐊))
    (hs : FrontSeg (𝐊) G₀ p₀ (.wrap w X chi a) i) (hi : i ≤ 2 * Y.length)
    (he : UnderE (.compL :: p₀) (partL q o k) E₀) (hq : EdgePart q) :
    LetterReadAt 𝐂 𝐄 (compressedBase (𝐅 (𝐃₀)) ((.compL :: p₀) ++ q) 𝐨) o k := by
  obtain ⟨t, b, ht, hu⟩ := h.edge_sync hv hs hi he hq
  refine LetterReadAt.of_under hf hL hu ?_ rfl
  have h₀ : compressedSub (𝐅 G₀) p₀ = some (𝐅 (.wrap w X chi a)) := compressedSub_flatten (FamDiscAt.sub hs.fam)
  have h₁ : compressedSub (𝐅 G) t = some (𝐅 (.wrap w X chi b)) := compressedSub_flatten (FamDiscAt.sub ht.seg.fam)
  simp only [partL, List.nil_append, List.cons_append]
  change compressedBase (𝐅 G) (t ++ q) 𝐨 = compressedBase (𝐅 G₀) (p₀ ++ q) 𝐨
  rw [compressedBase_append_at _ h₁, compressedBase_append_at _ h₀, ht.base]
  rcases hq with rfl | rfl <;> rfl

end SymPlGH.Paper.Section14Record
