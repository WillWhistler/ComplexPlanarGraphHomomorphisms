module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupWidths
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase
public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes

/-!
# The middle of the rotation before its final pairing

The target is the child target between two pieces of equal length. The path
to the child is the same path as in the geometric entries of the rotation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Layout
variable {P : PlusData}

/-- At path p the child lies in the middle of the target with n places on either side. -/
structure RotMidLayout (W : WordProgram) (F J : CExpr P.R.signature) (p : List Step) (n : ℕ) : Prop where
  sub : compressedSub F p = some J
  tgt : ∀ o, ∃ L R : List ((ℕ × ℕ) × Bool), L.length = n ∧ R.length = n ∧
    runTgt W F o = L ++ runTgt W J (compressedBase F p o) ++ R

variable {W : WordProgram} {F G J : CExpr P.R.signature} {p q : List Step} {m n : ℕ}

theorem RotMidLayout.refl (W : WordProgram) (J : CExpr P.R.signature) : RotMidLayout W J J [] 0 :=
  ⟨by simp only [compressedSub], fun o => ⟨[], [], rfl, rfl, by simp [compressedBase]⟩⟩

theorem RotMidLayout.trans (h : RotMidLayout W F G p m) (h' : RotMidLayout W G J q n) :
    RotMidLayout W F J (p ++ q) (m+n) := by
  refine ⟨(compressedSub_append (P := P) q h.sub).trans h'.sub, fun o => ?_⟩
  obtain ⟨A, B, ha, hb, hf⟩ := h.tgt o
  obtain ⟨L, R, hl, hr, hg⟩ := h'.tgt (compressedBase F p o)
  refine ⟨A ++ L, R ++ B, by rw [List.length_append,ha,hl],
    by rw [List.length_append,hr,hb,Nat.add_comm], ?_⟩
  rw [compressedBase_append_at q h.sub o, hf, hg]
  simp only [List.append_assoc]

theorem RotMidLayout.length (h : RotMidLayout W F J p n) (o : ℕ) :
    (runTgt W F o).length = 2*n + (runTgt W J (compressedBase F p o)).length := by
  obtain ⟨L, R, hl, hr, hf⟩ := h.tgt o
  rw [hf, List.length_append, List.length_append, hl, hr]
  omega

theorem RotMidLayout.get (h : RotMidLayout W F J p n) (o j : ℕ)
    (hj : j < (runTgt W J (compressedBase F p o)).length) :
    (runTgt W F o)[n+j]? = (runTgt W J (compressedBase F p o))[j]? := by
  obtain ⟨L, R, hl, _, hf⟩ := h.tgt o
  rw [hf, List.getElem?_append_left (by rw [List.length_append, hl]; omega),
    List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem RotMidLayout.get_fst (h : RotMidLayout W F J p n) (o j : ℕ)
    (hj : j < (runTgt W J (compressedBase F p o)).length) :
    ((runTgt W F o).map Prod.fst)[n+j]? =
      ((runTgt W J (compressedBase F p o)).map Prod.fst)[j]? := by
  rw [List.getElem?_map, List.getElem?_map, h.get o j hj]

end Layout

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐃" => Disc Letter (Section14Composite.Piece P)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)

theorem rotMid_local (v : Word) (e : Term Letter (Section14Composite.Piece P)) (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (.local v (some e) (.disc Δ .nil))) (𝐅 Δ) [.compR, .tens_l] 0 := by
  change RotMidLayout (𝐖) (.comp (flatten Cat ws e) (.tensor (𝐅 Δ) (𝐈 []))) _ _ _
  refine ⟨by simp only [compressedSub], fun o => ⟨[], [], rfl, rfl, ?_⟩⟩
  have hem (a : ℕ) : runTgt (𝐖) (𝐈 []) a = [] := List.length_eq_zero_iff.mp
    (bandIds_tgt Cat ws [] PlusCatalogue.listed_nil a)
  simp only [runTgt, hem, compressedBase, List.nil_append]

theorem rotMid_incl (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (inclR oR oL (inclL Cat oR oL Δ))) (𝐅 Δ) (inclPre oR ++ inclPre oL) 0 := by
  cases oR <;> cases oL <;> simp only [inclR, inclL]
  · exact .refl _ _
  · exact rotMid_local _ _ _ _ _
  · exact rotMid_local _ _ _ _ _
  · exact (rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _)

theorem rotMid_adj (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (adjL Cat oR oL (adjR Cat oR oL Δ))) (𝐅 Δ) (inclPre oL ++ inclPre oR) 0 := by
  cases oL <;> cases oR <;> simp only [adjL, adjR]
  · exact .refl _ _
  · exact rotMid_local _ _ _ _ _
  · exact rotMid_local _ _ _ _ _
  · exact (rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _)

theorem rotMid_seam (s : 𝐒) (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (seamDisc Cat oR oL s Δ)) (𝐅 Δ) (seamPre s) 0 := by
  obtain ⟨sR,sL⟩ := s
  cases sL <;> cases sR <;> simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR]
  · exact .refl _ _
  · exact (rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _)
  · exact (rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _)
  · exact ((rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _)).trans
      ((rotMid_local Cat ws _ _ _).trans (rotMid_local Cat ws _ _ _))

theorem rotMid_wrap (hW : Cat.WordsListed ws) (q : ℕ × Bool) (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (rotWrap Cat ws oR oL q Δ)) (𝐅 Δ)
      [.compR, .compR, .tens_r, .tens_l] (Cat.pws ws [q]).length := by
  let w := Cat.pws ws [q]
  let z := dualStr (𝐊) w
  let A := CExpr.tensor (𝐈 (rotSideColours Cat oR ++ rotSideColours Cat oL))
    (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w))
  let B := CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐈 z)
  change RotMidLayout (𝐖) (.comp A (.comp B (.tensor (𝐈 w) (.tensor (𝐅 Δ) (𝐈 z))))) _ _ w.length
  have hw : Cat.Listed w := by
    simpa only [w, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  have hz : Cat.Listed z := by
    rw [show z = WordNode.dualWord w from dualStr_eq Cat ws w]
    exact PlusCatalogue.listed_dual.mpr hw
  refine ⟨by simp only [compressedSub], fun o => ?_⟩
  simp only [runTgt, compressedBase]
  refine ⟨runTgt (𝐖) (𝐈 w) (o + leafCount A + leafCount B),
    runTgt (𝐖) (𝐈 z) (o + leafCount A + leafCount B + leafCount (𝐈 w) + leafCount (𝐅 Δ)),
    bandIds_tgt Cat ws w hw _, ?_, ?_⟩
  · rw [bandIds_tgt Cat ws z hz]; simp [z, dualStr]
  · rw [List.append_assoc]

theorem rotMid_wraps (hW : Cat.WordsListed ws)
    (ss : List (𝐒)) (D : List (ℕ × Bool)) (Δ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (rotWraps' Cat ws oR oL ss D Δ)) (𝐅 Δ)
      (seamInnerSteps ss D.length) (Cat.pws ws D).length := by
  induction D generalizing ss with
  | nil => exact .refl _ _
  | cons q qs ih =>
    cases qs with
    | nil => exact rotMid_wrap Cat ws oR oL hW q Δ
    | cons r rs =>
      let E := rotWraps' Cat ws oR oL ss.tail (r :: rs) Δ
      have h := ((rotMid_wrap Cat ws oR oL hW q (seamDisc Cat oR oL (ss.headD (none,none)) E)).trans
        (rotMid_seam Cat ws oR oL (ss.headD (none,none)) E)).trans (ih ss.tail)
      have hw : Cat.pws ws (q :: r :: rs) = Cat.pws ws [q] ++ Cat.pws ws (r :: rs) := by
        simp [PlusCatalogue.pws]
      rw [rotWraps', hw, List.length_append]
      simpa only [List.length_cons, seamInnerSteps, Nat.add_zero] using h

/-- Path from the expression before pairing to the original map. -/
def rotMidPath (ss : List (𝐒)) (D : List (ℕ × Bool)) : List Step :=
  inclPre oR ++ inclPre oL ++ seamInnerSteps ss D.length ++ inclPre oL ++ inclPre oR

/-- The middle of the expression of the map before its final pairing. -/
abbrev rotMidDisc (ss : List (𝐒)) (D : List (ℕ × Bool)) (dJ : 𝐃) : 𝐃 :=
  inclR oR oL (inclL Cat oR oL (rotWraps' Cat ws oR oL ss D (adjL Cat oR oL (adjR Cat oR oL dJ))))

theorem rotMid_layout (hW : Cat.WordsListed ws) (ss : List (𝐒)) (D : List (ℕ × Bool)) (dJ : 𝐃) :
    RotMidLayout (𝐖) (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (𝐅 dJ)
      (rotMidPath oR oL ss D) (Cat.pws ws D).length := by
  have h := ((rotMid_incl Cat ws oR oL _).trans
    (rotMid_wraps Cat ws oR oL hW ss D (adjL Cat oR oL (adjR Cat oR oL dJ)))).trans
      (rotMid_adj Cat ws oR oL dJ)
  simpa only [rotMidPath, rotMidDisc, List.append_assoc, Nat.add_zero, Nat.zero_add] using h


variable (ss : List (𝐒)) (D : List (ℕ × Bool)) (dJ : 𝐃)

local notation "𝐌" => 𝐅 (rotMidDisc Cat ws oR oL ss D dJ)
local notation "𝐉" => 𝐅 dJ
local notation "𝐧" => (Cat.pws ws D).length

/-- Offset of J from the first leaf of the rotation. The pairing adds nothing
on the way in, since the original disc occurs in its left arm. -/
abbrev rotMidChildBase (o : ℕ) : ℕ :=
  compressedBase (𝐌) (rotMidPath oR oL ss D) o

local notation "𝐨𝐉" => rotMidChildBase Cat ws oR oL ss D dJ

theorem rotMid_tgt (hW : Cat.WordsListed ws) (o j : ℕ)
    (hj : j < (runTgt (𝐖) (𝐉) (𝐨𝐉 o)).length) :
    (runTgt (𝐖) (𝐌) o)[(𝐧) + j]? = (runTgt (𝐖) (𝐉) (𝐨𝐉 o))[j]? :=
  (rotMid_layout Cat ws oR oL hW ss D dJ).get o j hj

theorem rotMid_length (hW : Cat.WordsListed ws) (o : ℕ) :
    (runTgt (𝐖) (𝐌) o).length = 2 * (𝐧) + (runTgt (𝐖) (𝐉) (𝐨𝐉 o)).length :=
  (rotMid_layout Cat ws oR oL hW ss D dJ).length o

local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐑" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)

/-- The width at a rotation is the sum on the original ports. -/
theorem rotMid_rotation (hW : Cat.WordsListed ws) (c₁ : List Item) :
    RotMidLayout (𝐖) (𝐅 (rotMidDisc Cat ws oR oL ss (𝐐) dJ)) (𝐉)
      (rotMidPath oR oL ss (𝐐)) (portLens (𝐖) (Cat.ports ws c₁)).sum := by
  have h := rotMid_layout Cat ws oR oL hW ss (𝐐) dJ
  rw [rot_pws_rotPorts, pws_dualPorts] at h
  rw [portLens_sum]
  simpa only [WordNode.dualWord, List.length_reverse, List.length_map,
    PlusCatalogue.pws, PlusCatalogue.portsWord] using h

/-- The path and leaf offset computed from the full expression, as in rotMapE'. -/
theorem rotMid_full (hW : Cat.WordsListed ws) (c₁ c₂ : List Item) (o : ℕ) :
    let p := [Step.compL] ++ inclPre oR ++ inclPre oL ++ seamInnerSteps ss (𝐐).length ++
      inclPre oL ++ inclPre oR
    compressedSub (𝐑) p = some (𝐉) ∧
      compressedBase (𝐑) p o = rotMidChildBase Cat ws oR oL ss (𝐐) dJ o := by
  have h := (rotMid_layout Cat ws oR oL hW ss (𝐐) dJ).sub
  simp only [rotMidPath, List.append_assoc] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append, rotMidChildBase, rotMidPath]
  exact ⟨h, rfl⟩


end SymPlGH.Paper.Section14Record
