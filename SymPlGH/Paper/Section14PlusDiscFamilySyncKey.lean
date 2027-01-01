module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncBases
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontMid
public import SymPlGH.Paper.Section14PlusDiscFamilyRotIdxAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotArmAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! # The actual reads of the ports of a rotation after later insertions -/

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
local notation "𝐃₀" => Disc.pairing 𝐆 [] Y R pp
local notation "𝐨" => compressedBase 𝐂 path 0
local notation "𝐢" => DiscInnerE (𝐊) isDiscL splitAtL cutAtL (𝐃₀) E₀ (𝐃) E σ
local notation "𝐑" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩) 𝐩 rest oCq oP₁ oQ oP oZ oR'
local notation "𝐭" j:arg => rotWrapPath oR oL ss (lensSplit 𝐥 j).1
local notation "𝐁" j:arg => rotCupKey oR oL ss 𝐥 j
local notation "𝐪" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩)

variable (h : 𝐢) (hf : FamDiscAt Δ path (𝐃)) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : (𝐃₀).Valid (𝐊)) (hn : 𝐧 ≤ 2 * Y.length)

include h hf hL hv hn in
theorem rotEdge_read {q : List Step} (hj : j < 𝐥.sum)
    (he : partL ((𝐭 j) ++ q) o k ∈ E₀) (hq : EdgePart q) :
    LetterReadAt 𝐂 𝐄 (compressedBase (𝐅 (𝐃₀)) ((𝐭 j) ++ q) 𝐨) o k := by
  have hj' : j < 𝐧 := by
    have heq : 𝐥.sum = 𝐧 := (congrArg List.sum (portLens_dualPorts (𝐖) 𝐩)).trans (List.sum_reverse _)
    exact heq ▸ hj
  obtain ⟨pre, a, suf, t, hp, ht, rfl⟩ := rotArm_position Cat r.program c₁ hj'
  have hs := frontEdge_layout Cat r.program oR oL ss dJ hp
  have hi : (Cat.pws r.program pre).length ≤ 2 * Y.length := by omega
  rw [lensSplit_rot Cat r.program c₁ hp ht] at he ⊢
  refine LetterReadAt.edge h hf hL hv hs hi ?_ hq
  exact ⟨_, he, rfl, rfl, rfl⟩


local notation "𝐛" j:arg => (compressedBase (𝐅 (𝐃₀)) (𝐁 j).1 𝐨 + (𝐁 j).2.1, (𝐁 j).2.2)
local notation "𝐠" j:arg => (compressedBase (𝐅 (𝐃₀))
    ((𝐭 j) ++ [Step.compR, Step.compR, Step.tens_l]) 𝐨 + (lensSplit 𝐥 j).2, 0)

variable (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
  (hap : 𝐄.Pairwise (CoverApart extCov))
  (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
  (hsub : ∀ e ∈ 𝐑, e ∈ E₀)

include h hf hL hv hn hext hap hg hsub in
theorem rotReads_sync :
    (∀ x j, cupGroupIndex 𝐥 oCq x = some j → U x → 𝐌 x = 𝐛 j) ∧
    (∀ (x : ℕ × ℕ) j, oP₁ ≤ x.1 → identsLetter (portLens (𝐖) 𝐩) (x.1 - oP₁) x.2 = some j →
      U x → 𝐌 x = 𝐛 (𝐧 - 1 - j)) ∧
    (∀ (x : ℕ × ℕ) j, oQ ≤ x.1 → identsLetter 𝐥 (x.1 - oQ) x.2 = some j → U x → 𝐌 x = 𝐠 j) ∧
    (∀ (x : ℕ × ℕ) j, oP ≤ x.1 → identsLetter (portLens (𝐖) 𝐩) (x.1 - oP) x.2 = some j →
      U x → 𝐌 x = 𝐛 (𝐧 - 1 - j)) ∧
    (∀ x j, capGroupIndex (portLens (𝐖) 𝐩) oZ x = some j → U x →
      𝐌 x = (𝐨 + leafCount (𝐅 G) + 1 + capSlotBase Cat r.program 𝐪 j, 0)) := by
  have hread : ∀ j < 𝐥.sum, ∀ (x : ℕ × ℕ),
      partL (𝐁 j).1 x.1 (.ext rotOneTag [x.2, (𝐁 j).2.1, (𝐁 j).2.2]) ∈ 𝐑 → U x →
      𝐌 x = (compressedBase (𝐅 (𝐃₀)) (𝐁 j).1 𝐨 + (𝐁 j).2.1, 0) := by
    intro j hj x hm _
    have hh := rotEdge_read (q := [Step.compL, Step.tens_r]) h hf hL hv hn hj (hsub _ hm) (.inl rfl)
    exact hh.one hext hap hg
  have hkey : ∀ j < 𝐧, 𝐛 j = (compressedBase (𝐅 (𝐃₀)) (𝐁 j).1 𝐨 + (𝐁 j).2.1, 0) :=
    fun _ _ => rfl
  refine ⟨rotRead_cupAt hread hkey, rotRead_P₁At hread hkey, ?_, rotRead_PAt hread hkey, ?_⟩
  · intro x j ho hj _
    have hlt : j < 𝐥.sum := (identsLetter_bounds hj).2
    obtain ⟨hi, ha, hb, hj'⟩ := lensSplit_active hlt
    let t := (lensSplit 𝐥 j).1
    let p := rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l]
    let a := (𝐥.take t).sum
    have ht : t < (dualPorts 𝐩).length := by simpa only [t, cupGroupLens, List.length_map] using hi
    change a ≤ j at ha
    change j < a + 𝐥.getD t 0 at hb
    change (lensSplit 𝐥 j).2 = j - a at hj'
    simp only [List.getD] at hb
    let e := partL p oQ (.idents 𝐥 a (some (a + 𝐥.getD t 0)))
    have hmem : e ∈ 𝐑 := by
      simp only [rotPortEntries, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))))
    have hh := rotEdge_read (q := [Step.compR, Step.compR, Step.tens_l]) h hf hL hv hn hlt
      (hsub _ hmem) (.inr rfl)
    rw [hh.idents hext hap ho hj (by simp [winOK, ha, hb]), hj']
  · refine rotRead_capAt (F := (𝐅 G)) (rest := rest) (oD := 𝐨) (oR := oR) (oL := oL)
      (ss := ss) (oCq := oCq) (oP₁ := oP₁) (oQ := oQ) (oP := oP) (oR' := oR') ?_
    intro j hj x hm _
    exact (LetterReadAt.cap h hf hL (underE_of_mem (hsub _ hm))).one hext hap hg

end SymPlGH.Paper.Section14Record
