module

public import SymPlGH.Paper.Section14RecordMoveWBClearLeglessState
public import SymPlGH.Paper.Section14RecordMoveWBClearDisk
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14RecordMoveCleanLegless

/-!
# The disk facts of the cleaned cleared state (proof of Theorem 14.10, `Clearing`)

`wbDiskFacts_clean₃`: the facts of the disk of the cleaned cleared state of a white bigon that the term needs
(`WBDiskFacts`), for the cleaning `clean₃`. The cleared state of the lift of a clean state has legless ghosts
(`wbClear_leglessGhosts`), so the cleaning keeps its white corners, the legs of its fringes, its inner white faces,
its pieces and its letters (`clean₃_legless`, `clean₃_kept`): the disk is the only white face holding `d`, off the
outer face, and it reads the first sides of the two stacks (`wbClear_disk_reading`), which are distinct legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **Two decorations with the same pairing, white corners and legs of the fringes read every face alike.** -/
theorem Deco.reading_congr_legs {D : Type} {dc dc' : Deco D} (hr : dc'.right = dc.right) (hs : dc'.seg = dc.seg)
    (hf : ∀ e, dc'.fringeLegs e = dc.fringeLegs e) (L : List D) : dc'.reading L = dc.reading L := by
  have he : ∀ w w', dc'.entry w w' = dc.entry w w' := by
    intro w w'; simp only [Deco.entry, hr, hs, hf]
  have hc : ∀ (p : D) (M : List D), dc'.chain p M = dc.chain p M := by
    intro p M
    induction M generalizing p with
    | nil => rfl
    | cons w ws ih => simp only [Deco.chain, ih, he]
  unfold Deco.reading
  cases L.getLast? with
  | none => rfl
  | some g => exact hc g L

/-- Two white faces of a state holding a common dart are the same. -/
theorem StateInv.white_eq_of_mem {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D] {st : OState D}
    (inv : StateInv Kt letters decs PM st) {w w' : WRec D} (hw : w ∈ st.whites) (hw' : w' ∈ st.whites) {x : D}
    (hx : x ∈ w.ds) (hx' : x ∈ w'.ds) : w = w' := by
  have nd := inv.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at nd
  have ndw : (st.whites.map (·.ds)).flatten.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  by_contra hne
  obtain ⟨A, B, e⟩ := List.append_of_mem hw
  have hw'AB : w' ∈ A ++ B := mem_of_mem_split (by rw [← e]; exact hw') (Ne.symm hne)
  rw [e, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at ndw
  rcases List.mem_append.mp hw'AB with h | h
  · exact (List.nodup_append.mp ndw).2.2 x (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h, hx'⟩) x
      (List.mem_append_left _ hx) rfl
  · exact (List.nodup_append.mp (List.nodup_append.mp ndw).2.1).2.2 x hx x
      (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h, hx'⟩) rfl

/-- **The disk facts of the cleaned cleared state**, for the cleaning `clean₃`. -/
theorem wbDiskFacts_clean₃ {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (laws : KitLaws Kt letters decs) :
    WBDiskFacts Kt letters decs PM (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.clean₃ Kt) := by
  intro Dt _ _ st ds c d hu hc hp hs hL h
  set L := st.liftAt c with hLdef
  set X := L.wbClear Kt d with hX
  have hleg : X.LeglessGhosts := wbClear_leglessGhosts laws hu hp hs hL h hc
  have FK := OState.clean₃_legless Kt hleg
  obtain ⟨kS, -, kP, -, -, kL, -, -⟩ := clean₃_kept Kt X
  obtain ⟨hoi, -, hbase, -, -, hwd, -, -, -, -⟩ := h.wbClear_spec laws hL
  have inv := hoi.inv
  have hS : X.S = L.S := OState.S_of_base hbase
  have hread := wbClear_disk_reading laws hL h
  have hr : (X.clean₃ Kt).deco.right = X.deco.right :=
    congrArg (fun S : PermutationSystem Dt => (⇑S.right : Dt → Dt)) kS
  have hdeco : ∀ M, (X.clean₃ Kt).deco.reading M = X.deco.reading M := fun M =>
    Deco.reading_congr_legs hr FK.1.seg FK.1.fringeLegs M
  have hdL : [facePerm L.S d, d] ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_left _ (List.mem_map_of_mem hwd)
  refine ⟨fun w hw hdw => ?_, fun ds₀ hp₀ hd₀ => ?_, ?_, ?_, ?_⟩
  · rw [FK.1.whites] at hw
    exact inv.white_eq_of_mem hw hwd hdw (by simp)
  · rw [kP] at hp₀
    have nd := inv.records.faceNodup
    rw [List.flatten_append] at nd
    have hdw : d ∈ (X.whites.map (·.ds)).flatten := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hwd, by simp⟩
    have hdo : d ∈ (facePieces X.pieces).flatten := by rw [hp₀]; simpa [facePieces] using hd₀
    rw [List.flatten_append] at nd
    exact (List.nodup_append.mp nd).2.2 d (List.mem_append_right _ hdw) d hdo rfl
  · rw [hdeco]; exact hread
  · have h₁ := inv.reading_legs_nodup hdL
    rw [hread, itemLegs_map_inl] at h₁
    exact h₁
  · show _ = _ ; rw [kL]; rfl

end SymPlGH.Paper.Section14Record
