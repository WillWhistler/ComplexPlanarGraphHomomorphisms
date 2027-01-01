module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDet
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetRead
public import SymPlGH.Paper.Section14PlusDetachedSimCrossing

/-! # Marked letters and outputs of a detached crossing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {ip op : CExpr P.R.signature → H} {l : H} {x : ℕ × ℕ} {a : Fin RT.letters} {o : ℕ}
    {U : ℕ × ℕ → Prop} {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐎" => outPC T P.X 𝐖

theorem entLeafLet {W : WordProgram} {tm : CExpr P.R.signature}
    (h : LeafEntry T ip op P.X W l tm o x a) : LeafLet W tm o x :=
  LeafEntry.toLeafLet h

/-- The two outside identities flank the child's output. -/
private theorem entDetTgt (h : x ∈ (runTgt 𝐖 𝐭𝐦 o).map Prod.fst) :
    (x.1 = o + 15 ∧ x.2 < 𝐧) ∨ x ∈ (runTgt 𝐖 cj (o + 16)).map Prod.fst ∨
    (x.1 = o + 16 + leafCount cj ∧ x.2 < 𝐧) := by
  simp only [runTgt, leafCount, leafCount_crossRight1, dualPort_length, List.map_append, List.mem_append] at h
  rcases h with h | h | h
  · simp only [lettersAt, List.map_map, List.mem_map, List.mem_range] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact Or.inl ⟨rfl,hu⟩
  · exact Or.inr (Or.inl h)
  · simp only [lettersAt, List.map_map, List.mem_map, List.mem_range] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact Or.inr (Or.inr ⟨rfl,hu⟩)

theorem entDetOuter (h : x ∈ (runTgt 𝐖 𝐭𝐦 o).map Prod.fst)
    (ho : x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj) :
    ∃ b u, detCrossStrand 𝐧 o (leafCount cj) x = some (b,u) ∧ u < 𝐧 := by
  rcases entDetTgt h with ⟨he, hu⟩ | hm | ⟨he, hu⟩
  · refine ⟨true, x.2, ?_, hu⟩
    unfold detCrossStrand
    split_ifs <;> first | rfl | omega
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1,h2,-⟩ := runTgt_isLetter _ _ _ hy
    omega
  · refine ⟨false, 𝐧 - 1 - x.2, ?_, by omega⟩
    unfold detCrossStrand
    split_ifs <;> first | rfl | omega

theorem entDetInner (h : detEntU 𝐖 U 𝐭𝐦 o x)
    (h1 : o + 16 ≤ x.1) (h2 : x.1 < o + 16 + leafCount cj) :
    detEntU 𝐖 U cj (o + 16) x := by
  rcases h with hu | ht
  · exact Or.inl hu
  rcases entDetTgt ht with ⟨he,-⟩ | hm | ⟨he,-⟩
  · omega
  · exact Or.inr hm
  · omega

/-- Restricting to the child's leaves picks up the right lift of the dual port. -/
theorem entDetChild (h : LeafEntry T ip 𝐎 P.X 𝐖 l 𝐭𝐦 o x a)
    (h1 : o + 16 ≤ x.1) (h2 : x.1 < o + 16 + leafCount cj) :
    LeafEntry T ip 𝐎 P.X 𝐖 (permLift (𝐎 (.identity 𝐘d)) l) cj (o + 16) x a := by
  obtain ⟨e,he,k,hk⟩ := h
  have hx := leafEntry_offset (RT := RT) (a := a) (outP := 𝐎) 𝐖 he (hk.imp And.left And.left)
  refine ⟨e,?_,k,hk⟩
  rw [leafInfo, List.mem_append] at he
  rcases he with he | he
  · have hh := (leafInfo_range _ _ _ _ he).2.1
    simp only [leafCount] at hh
    omega
  rw [leafInfo, List.mem_append] at he
  rcases he with he | he
  · have hh := (leafInfo_range _ _ _ _ he).2.1
    simp only [leafCount, leafCount_crossRight1] at hh
    omega
  rw [leafInfo, List.mem_append] at he
  rcases he with he | he
  · have hh := (leafInfo_range _ _ _ _ he).2.1
    simp only [leafCount, leafCount_crossRight1] at hh
    omega
  rw [leafInfo, List.mem_append] at he
  rcases he with he | he
  · simpa only [leafCount, leafCount_crossRight1] using he
  · have hh := (leafInfo_range _ _ _ _ he).1
    simp only [leafCount, leafCount_crossRight1] at hh
    omega


end SymPlGH.Paper.Section14Record
