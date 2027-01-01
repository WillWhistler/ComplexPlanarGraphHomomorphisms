module

public import SymPlGH.Paper.Section14PlusDiscFamilyHeadLocal
public import SymPlGH.Paper.Section14PlusDiscRotSidesRead

/-! # Reading an original side address in the final table -/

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



variable {G₀ G a : Disc Letter (Section14Composite.Piece P)} {Y R R' w X : Word}
  {pp : Section14Composite.Piece P} {chi : Term Letter (Section14Composite.Piece P)}
  {E₀ : List LetterEntry} {σ : ℕ → ℕ} {i : ℕ}

local notation "𝐃" => Disc.pairing G [] Y R' pp
local notation "𝐃₀" => Disc.pairing G₀ [] Y R pp
local notation "𝐨" => compressedBase 𝐂 path 0
local notation "𝐢" => DiscInnerE (𝐊) isDiscL splitAtL cutAtL (𝐃₀) E₀ (𝐃) E σ

variable (h : 𝐢) (hf : FamDiscAt Δ path (𝐃)) (hL : ∀ e ∈ E, UnderE path e 𝐄)

include h hf hL


theorem LetterReadAt.localMap {p₀ t : List Step}
    (hv : (𝐃₀).Valid (𝐊))
    (hs : FrontSeg (𝐊) G₀ p₀ (.local w (some chi) (.disc a .nil)) i) (hi : i ≤ 2 * Y.length)
    (he : UnderE (.compL :: p₀) (partL (.compL :: t) o k) E₀) :
    LetterReadAt 𝐂 𝐄 (compressedBase (𝐅 (𝐃₀)) ((.compL :: p₀) ++ (.compL :: t)) 𝐨) o k := by
  obtain ⟨s,b,ht,hu⟩ := h.local_sync hv hs hi he (t := t) rfl
  refine LetterReadAt.of_under hf hL hu ?_ rfl
  have h₀ : compressedSub (𝐅 G₀) p₀ = some (𝐅 (.local w (some chi) (.disc a .nil))) :=
    compressedSub_flatten (FamDiscAt.sub hs.fam)
  have h₁ : compressedSub (𝐅 G) s = some (𝐅 (.local w (some chi) b)) :=
    compressedSub_flatten (FamDiscAt.sub ht.seg.fam)
  change compressedBase (𝐅 G) (s ++ (.compL :: t)) 𝐨 =
    compressedBase (𝐅 G₀) (p₀ ++ (.compL :: t)) 𝐨
  rw [compressedBase_append_at _ h₁, compressedBase_append_at _ h₀, ht.base]
  rfl

theorem LetterReadAt.head {u : ℕ}
    (hv : (𝐃₀).Valid (𝐊)) (hn : u ≤ 2 * Y.length) (hq : PairHead (𝐊) G₀ u q)
    (he : partL q o k ∈ E₀) :
    LetterReadAt 𝐂 𝐄 (compressedBase (𝐅 (𝐃₀)) q 𝐨) o k := by
  obtain ⟨q', rfl, p, i, hi, hq⟩ := hq
  rcases hq with ⟨w,chi,a,t,hs,rfl⟩ | ⟨w,X,chi,a,hs,rfl⟩
  · exact LetterReadAt.localMap (t := t) h hf hL hv hs (hi.trans hn) ⟨_,he,rfl,rfl,rfl⟩
  · exact LetterReadAt.edge (q := [.compL,.tens_r]) h hf hL hv hs (hi.trans hn)
      ⟨_,he,rfl,rfl,rfl⟩ (.inl rfl)

theorem letterMapD'_head {u : ℕ} {y : ℕ × ℕ} {p dl dp : ℕ}
    (hv : (𝐃₀).Valid (𝐊)) (hn : u ≤ 2 * Y.length) (hq : PairHead (𝐊) G₀ u q)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (he : partL q o (.ext rotOneTag [p,dl,dp]) ∈ E₀)
    (hy : letterAtEntry (𝐖) (𝐅 (𝐃₀)) extMapOne (partL q o (.ext rotOneTag [p,dl,dp])) x = some y) :
    𝐌 x = (𝐨 + y.1,y.2) := by
  rw [letterAtEntry_partL] at hy
  split at hy
  · subst x
    cases hy
    have hh := (LetterReadAt.head h hf hL hv hn hq he).one (x := (o,p)) hext hap hg
    have hb : compressedBase (𝐅 (𝐃₀)) q 𝐨 = 𝐨 + compressedBase (𝐅 (𝐃₀)) q 0 := by
      simpa using compressedBase_add (𝐅 (𝐃₀)) q 𝐨 0
    simpa only [hb, Nat.add_assoc] using hh
  · cases hy

end SymPlGH.Paper.Section14Record
