module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxIStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentAbove

/-!
# The runs of the shaded doubled leaf: the row up to the record before the box (Lemma
14.39(d))

From the record of the start of the row with the expressions of the move and of the cups, the two rotations of `W`, the
cup of the string of `I` with the crossing `2b`, the cups of the strings of the trees of the left side with their
crossings, and the exchange of the sides of the new crossings lead to the record before the box, each step keeping the
runs of the diagram; the record before the box has the facts of the row (`Record.slPreBox_row_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {d : ℕ}

theorem slNestCups_mem (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ), ∀ e ∈ slNestCups ws ps n c pos,
    ∃ p ∈ ps, ∃ a i, e = .placeCup p a i
  | [], _, _, _, e, he => by simp [slNestCups] at he
  | p :: ps, n, c, pos, e, he => by
    rw [slNestCups_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨p, List.mem_cons_self, c, pos, rfl⟩
    · obtain ⟨q, hq, a, i, rfl⟩ := slNestCups_mem ws ps (n + 1) n _ e he
      exact ⟨q, List.mem_cons_of_mem _ hq, a, i, rfl⟩

section Core

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The row up to the record before the box**, given the readings of `W` along the row and the cuts of the target
items. -/
theorem Record.slPreBox_row_core (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hI : RunInv K r) (h : SLShape r d) (hWE : SLWEnds r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems) (hcovr : Record.Covered Cat K r)
    {R : Record} (hIR : RunInv K R) (hcovR : Record.Covered Cat K R) (hR₂ : (r.slRf₂ ops d).1.Extends R)
    (hRpL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
    (hFC₀ : FaceCover Cat K (r.slRrE (r.slCupR ops R d) d))
    {loI loL : Bool} {Pre Mid Post Q₁ Q₂ Q₃ : List RItem} {AI BI AL BL : List Item}
    (hrd₂ : (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d)) =
      cupInOld loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post)
    (hnew : cupInNewOpt (r.sbParts d).sI.1 loI Pre Mid
        ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post (2 * r.sbKeyBound) =
      slLeftRead loL Q₁ Q₂ Q₃ [] [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d))))
    (hlegs : R.exprLegs K (r.slRf₂ ops d).2.node = some ([], AI ++ BI))
    (hpI : (itemsWord R.program AI).length = r.slPosI R d)
    (hlenAI : (itemsWord R.program AI).length = sbItemsLen R.program
      (cupInSite loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (hLL : AL ++ BL = AI ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ BI)
    (hpL : (itemsWord R.program AL).length = r.slPosL R d)
    (hlenAL : (itemsWord R.program AL).length = sbItemsLen R.program
      (slLeftSite loL Q₁ Q₂ [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (htin : ∀ it ∈ AI ++ BI, it.InProgram r.program)
    (hpcs : ∀ q ∈ r.sbIPieces d, q < (r.sbParts d).sI.2.length)
    (hpcsL : ∀ q ∈ r.sbLeftPieces d, q < (r.sbParts d).sL.2.length)
    (hflip : (r.slPreRead d).map (flipItem (r.sbNewKeys d)) =
      slLeftRead loL Q₁ Q₂ Q₃ ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
        (nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) [])
    (hQ : ∀ it ∈ Q₁ ++ Q₂ ++ Q₃, it.key ∈ r.sbNewKeys d → it ∈ r.sbSide2b d true ++ r.sbSide2b d false) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slRrE (r.slCupR ops R d) d :: rs) ∧
      rs.getLastD (r.slRrE (r.slCupR ops R d) d) = r.slPreBox ops R d ∧
      Record.WrapFacts Cat K (r.slPreBox ops R d) := by
  set Rc := r.slCupR ops R d with hRc
  set c₀ := (r.slRf₂ ops d).2.node with hc₀def
  have hWlt := hWE.W_lt
  have hO : OldExprs K R := ⟨hIR.backward, hIR.exprsBelow, hIR.typed, hK⟩
  have hc₀ : c₀ < R.exprs.length := Record.exprLegs_lt hlegs
  obtain ⟨mL, hmL⟩ := hRpL
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hsIsL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [hmI]; simp
  have hRlen : (r.sbParts d).sL.2.length ≤ R.program.length := by rw [hmL]; simp
  have hrR : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr]; simp
  have hinR : ∀ it ∈ AL ++ BL, it.InProgram R.program := by
    intro it hit
    rw [hLL] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((hit | hit) | hit) | hit
    · have := htin it (List.mem_append_left _ hit)
      cases it with
      | node i b => show i < R.program.length; have : i < r.program.length := this; omega
      | wire a => trivial
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
      show q < R.program.length; have := hpcs q hq; omega
    · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
      obtain ⟨q, hq, rfl⟩ := hit
      show q < R.program.length; have := hpcs q hq; omega
    · have := htin it (List.mem_append_right _ hit)
      cases it with
      | node i b => show i < R.program.length; have : i < r.program.length := this; omega
      | wire a => trivial
  obtain ⟨hORc, hlenRc, hpRc, heRc⟩ := Record.slCupR_oldExprs ops (r := r) (d := d) hO hIR.wordsNonempty hc₀ hlegs hpI
    hLL hpL hinR (fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · have := hpcs q hq; omega
      · have := hpcsL q hq; omega)
  have hcovRc : Record.Covered Cat K Rc := by
    intro e he
    rw [heRc] at he
    show Cat.NodeCovered Rc.program K e
    rw [hpRc]
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hcovR e he
    · obtain ⟨q, hq, a, i, rfl⟩ := slNestCups_mem _ _ _ _ _ e he
      show q < R.program.length; have := hpcs q hq; omega
    · obtain ⟨q, hq, a, i, rfl⟩ := slNestCups_mem _ _ _ _ _ e he
      show q < R.program.length; have := hpcsL q hq; omega
  have hERc : R.Extends Rc := ⟨⟨[], by rw [hpRc, List.append_nil]⟩, ⟨_, by rw [heRc, List.append_assoc]⟩⟩
  have hEr : r.Extends Rc := by
    obtain ⟨mR, hmR⟩ := hR₂.program
    obtain ⟨eR, heR⟩ := hR₂.exprs
    have h₀ : r.Extends (r.slRf₂ ops d).1 :=
      slExt_trans (program_extends' r (r.slProgram d) (Record.slProgram_extends hI d))
        (show (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 from
          slExt_trans (slRotItems_extends ops _ (r.slRf₀ d)) (slRotItems_extends ops _ _))
    exact slExt_trans h₀ (slExt_trans hR₂ hERc)
  have hRc₂ : (r.slRf₂ ops d).1.Extends Rc := slExt_trans hR₂ hERc
  have hWNc : ∀ p < Rc.program.length, Rc.program.word p ≠ [] := by rw [hpRc]; exact hIR.wordsNonempty
  have hRpc : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more := ⟨mL, by rw [hpRc, hmL]⟩
  -- the start of the row
  have F₀ := Record.slRrE_wrapFacts (Cat := Cat) hI h hK hORc hcovRc hEr hFC₀
  have hfl0 : 0 < r.faces.length := by omega
  have hno₀ := Record.slRrE_noOcc (Cat := Cat) (d := d) hI h hCat hNew hK hF hORc.backward hcovr hEr hfl0
  -- the rotations
  obtain ⟨rs₁, s₂, hch₁, hl₁, F₂, hsh₂, hfl₂, hrd₂', hcon₂, hoth₂, hdarts₂, hno₂, hall₂⟩ :=
    Record.slRot_wrap (Cat := Cat) ops hI h hWE hK (hWL _) (hOW _) F₀ hEr hRc₂ hno₀ le_rfl
  rw [hrd₂] at hrd₂'
  -- the cup of `I`
  have hlegsc : Rc.exprLegs K c₀ = some ([], AI ++ BI) := by
    rw [exprLegs_extend hK hERc hIR.backward hIR.exprsBelow (itemsOn_of_wellTyped hIR.typed) _ hc₀]; exact hlegs
  obtain ⟨x₀, hx₀⟩ := Record.plusAt_some (Cat := Cat) (hWL _) (hOW _) hORc.typed hcovRc hlegsc
  have hexI : ∀ j (hj : j < (r.sbIPieces d).length), Rc.exprs[R.exprs.length + j]? =
      some ((slNestCups Rc.program (r.sbIPieces d) R.exprs.length c₀ (itemsWord Rc.program AI).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    rw [heRc, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_slNestCups]; exact hj), List.getElem?_eq_getElem, hpRc, hpI]
  obtain ⟨rs₂, s₃, hch₂, hl₂, F₃, hsh₃, hvt₃, hfl₃, hrd₃, hcon₃, hx₁, hno₃, hcr₃, hrdI₃, hsd₃, hiw₃, hkeys₃, hoth₃,
    hdarts₃, -⟩ :=
    Record.slIStage (Cat := Cat) hI h hJI hF hK hORc.typed hWNc (hWL _) (hOW _) hRpc hWlt F₂ hsh₂ hfl₂ hall₂ hrd₂'
      hcon₂ ⟨hx₀, hlegsc⟩ (by rw [hpRc]; exact hlenAI) htin (show c₀ < R.exprs.length from hc₀) hexI
      (by intro q h₁ h₂ hpos B; exact hno₂ q h₁ (by rw [hpRc]; omega) hpos B)
  rw [hnew] at hrd₃
  -- the cups of the trees of the left side
  set n₁ := R.exprs.length + (r.sbIPieces d).length with hn₁
  set c₁ := (if r.sbIPieces d = [] then c₀ else R.exprs.length + (r.sbIPieces d).length - 1) with hc₁
  rw [← hLL] at hx₁
  have st₀ := Record.slLeft_init (Cat := Cat) (n₁ := n₁) hI h hRpc hsh₂ hoth₂ hdarts₂ F₃ hsh₃ hvt₃ hfl₃ hrd₃ hcon₃ hx₁
    (by rw [hpRc]; exact hlenAL)
    (fun it hit => by
      rw [hLL] at hit
      simp only [List.mem_append] at hit
      rcases hit with ((hit | hit) | hit) | hit
      · have := htin it (List.mem_append_left _ hit)
        cases it with
        | node i b => show i < (r.sbParts d).sI.2.length; have : i < r.program.length := this; omega
        | wire a => trivial
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit; exact hpcs q hq
      · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
        obtain ⟨q, hq, rfl⟩ := hit; exact hpcs q hq
      · have := htin it (List.mem_append_right _ hit)
        cases it with
        | node i b => show i < (r.sbParts d).sI.2.length; have : i < r.program.length := this; omega
        | wire a => trivial)
    hno₃ hcr₃ hrdI₃ hsd₃ hiw₃ hkeys₃ hoth₃ hdarts₃ hWlt
  have hc₁n₁ : c₁ < n₁ := by
    rw [hc₁, hn₁]; split
    · omega
    · rename_i hne; have := List.length_pos_of_ne_nil hne; omega
  have hexL : ∀ j (hj : j < (r.sbLeftPieces d).length), Rc.exprs[n₁ + j]? =
      some ((slNestCups Rc.program (r.sbLeftPieces d) n₁ c₁ (itemsWord Rc.program AL).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    rw [heRc, List.getElem?_append_right (by simp [length_slNestCups]; omega)]
    simp only [List.length_append, length_slNestCups]
    rw [show n₁ + j - (R.exprs.length + (r.sbIPieces d).length) = j by omega, List.getElem?_eq_getElem, hpRc, hpL]
  obtain ⟨rs₃, hch₃, stF⟩ := Record.SlLeftState.run (Cat := Cat) hI h hJI hF hK hORc.typed hWNc (hWL _) (hOW _) hRpc hWlt
    hc₁n₁ hexL hx₁ _ _ _ _ _ _ _ _ _ st₀
  have key : leftKeysAt (2 * r.sbKeyBound + 1 + 0) (leftNodes (r.sbParts d).sI.2 (r.sbJI d)).1.length =
      r.sbLeftKeys d := by
    simp [leftKeysAt, Record.sbLeftKeys]; rfl
  rw [key, List.nil_append, List.nil_append, List.nil_append, List.append_nil] at stF
  obtain ⟨rs₄, hch₄, hl₄, FpB⟩ := Record.slPreBox_finish ops (R := R) hI h hWlt hJI (st := stF) (by
      simp only [Record.slCupExprs, slCupWrite, hc₁, hn₁, length_slNestCups, List.length_append]; rfl)
    hflip hQ
  -- the whole row
  obtain ⟨c₁₂, l₁₂⟩ := links_append hch₁ (by rw [hl₁]; exact hch₂)
  obtain ⟨c₁₃, l₁₃⟩ := links_append c₁₂ (by rw [l₁₂, hl₁, hl₂]; exact hch₃)
  obtain ⟨c₁₄, l₁₄⟩ := links_append c₁₃ (by rw [l₁₃, l₁₂, hl₁, hl₂]; exact hch₄)
  exact ⟨_, c₁₄, by rw [l₁₄, l₁₃, l₁₂, hl₁, hl₂, hl₄], FpB⟩

end Core

end SymPlGH.Paper.Section14Record
