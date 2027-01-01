module

public import SymPlGH.Decision.Even.Open.StateWBSplit

/-!
# The vacuum of `L` leaves the disk of a white bigon

A step of the unshaded bigon (proof of Theorem 14.10), on the open state. After clearing, the disk `[φ d, d]` reads the first sides of the two stacks; with the
state of a term `J(ω_B ⊗ ω_A)` of its normal form whose `L` current is `M`, the vacuum `ω_M` leaves the disk across the
stem of the deleted `Q` (`WBAt.vacTerm`): the stack of the deleted `Q` gains the strip of `[M]`, and the disk reads
the map `J(ω_B ⊗ I_M)` (`diskTerm`) on its reading followed by the new leg. Without an `L` current the disk already
reads that map.

* `diskTerm`: the map of a term of the normal form with the vacuum of `B` fed, its first `n` legs the output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

/-- **The map of a term with the vacuum of `B` fed**: on a list of indices, `J` with its first `n` indices as the
output and the others after the indices of `B`. -/
def diskTerm (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (τ : NFTerm) (n : ℕ) (l : List ℕ) : ℂ :=
  sumOver dim τ.B.toList fun b => τ.J (l.take n) (b ++ l.drop n) * vacProd vac τ.B.toList b

/-- Without an `L` current the state of a term is the map with the vacuum of `B` fed. -/
theorem NFTerm.state_none {dim : ℕ → ℕ} {vac : Letter → ℕ → ℂ} (τ : NFTerm) (hτ : τ.A = none) (l : List ℕ) :
    τ.state dim vac l = diskTerm dim vac τ l.length l := by
  simp only [NFTerm.state, NFTerm.word, hτ, Option.toList, List.append_nil, diskTerm, List.take_length,
    List.drop_length]

/-- The index of a new last entry. -/
theorem idxOf_append_singleton {a : ℕ} : ∀ (L : List ℕ), a ∉ L → (L ++ [a]).idxOf a = L.length
  | [], _ => by simp
  | b :: L, h => by
      have hb : b ≠ a := by
        rintro rfl
        exact h List.mem_cons_self
      rw [List.cons_append, List.idxOf_cons_ne _ hb, idxOf_append_singleton L (fun hm => h (List.mem_cons_of_mem _ hm)),
        List.length_cons]

variable {D : Type} [Fintype D] [DecidableEq D]

section Unique

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (inv : StateInv Kt letters decs PM st)

include inv in
/-- Two inner white faces sharing a dart are one. -/
theorem StateInv.white_eq_of_mem {w₁ w₂ : WRec D} (h₁ : w₁ ∈ st.whites) (h₂ : w₂ ∈ st.whites) {x : D} (x₁ : x ∈ w₁.ds)
    (x₂ : x ∈ w₂.ds) : w₁ = w₂ := by
  have nd := inv.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at nd
  have flat : (st.whites.map (·.ds)).flatten.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  have e := eq_of_mem_of_flatten_nodup flat (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂) x₁ x₂
  exact List.inj_on_of_nodup_map inv.whites_ds_nodup h₁ h₂ e

end Unique

section VacDefs

/-- **The map fed by the vacuum of `B`** of a term, on the reading of the disk and the new leg of the vacuum of `L`. -/
def wbVacMap (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (τ : NFTerm) : List ℕ → ℕ → ℂ := fun l a =>
  sumOver dim τ.B.toList fun b => τ.J l (b ++ [a]) * vacProd vac τ.B.toList b

/-- **Names for the vacuum of `L`** leaving the disk: `a₁` carries the flip of `M`, `a₂` carries `M`, both new after
the legs of the state and of its fringes, and distinct. -/
def VacNames (s : OState D) (M : Letter) (a₁ a₂ : ℕ) : Prop :=
  a₁ ∉ s.rootBareAvoid ∧ s.ltr a₁ = flipLetter M ∧ a₂ ∉ a₁ :: s.rootBareAvoid ∧ s.ltr a₂ = M

/-- **One choice of names for the vacuum of `L`** (`VacNames.of_supply`). -/
def OState.vacNames (s : OState D) (M : Letter) : ℕ × ℕ :=
  Classical.epsilon fun a : ℕ × ℕ => VacNames s M a.1 a.2

theorem VacNames.of_supply {s : OState D} (hf : Supply s.ltr) (M : Letter) :
    VacNames s M (s.vacNames M).1 (s.vacNames M).2 := by
  obtain ⟨a₁, ha₁, hl₁⟩ := hf s.rootBareAvoid (flipLetter M)
  obtain ⟨a₂, ha₂, hl₂⟩ := hf (a₁ :: s.rootBareAvoid) M
  exact Classical.epsilon_spec (p := fun a : ℕ × ℕ => VacNames s M a.1 a.2) ⟨(a₁, a₂), ha₁, hl₁, ha₂, hl₂⟩

/-- The record of `φ d` at a cleared white bigon, with the stack `psy` on the leaf of its deleted corner. -/
def OState.wbRecQ (s : OState D) (d : D) (dsy : List D) (psy : StripStack) (resty : List CTree) : VRec D :=
  ⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
    (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩

/-- **The state after the vacuum of the `L` current `M` of the term `τ` leaves the disk** of a cleared white bigon,
with the names `a₁`, `a₂` (`OState.vacExit`). -/
def OState.vacNext (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (s : OState D) (d : D) (dsy : List D) (psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (M : Letter) (a₁ a₂ : ℕ) : OState D :=
  s.vacExit (listSplit s.verts (s.wbRecQ d dsy psy resty)).1 (listSplit s.verts (s.wbRecQ d dsy psy resty)).2
    (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (s.wbRecQ d dsy psy resty).tree
    (s.S.left⁻¹ (s.S.right d)) M a₁ a₂ (wbVacMap dim vac τ) vac

end VacDefs

section Vac

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
  {s : OState D} {d : D}

/-- A current of a bank is on the letters of the kit: its folded emission is a decoder of the bank's shore. -/
theorem bank_letter (laws : KitLaws Kt letters decs) (fold : FoldedEmission Kt bank vac decs) {sh : Bool} {M : Letter}
    (hM : bank sh M) : M.1 ∈ letters := by
  obtain ⟨dd, hdd, hw, -⟩ := fold sh M hM
  exact laws.decLetters sh dd hdd (M.1, !M.2) (by rw [hw]; exact List.mem_singleton_self _)

/-- **The vacuum of the `L` current of a term leaves the disk**: with the disk of a cleared
white bigon reading the state of a term `J(ω_B ⊗ ω_A)` with `A = M`, the strip of `[M]` joins the stack of the deleted
`Q`, the disk reads `J(ω_B ⊗ I_M)` on its reading followed by the new leg, and the invariant, the value, the marks,
the map, the names of the corners, the black faces and the fringes are kept. -/
theorem WBAt.vacNext_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    (hs : OpenInv Kt letters decs PM s) (h : WBAt s d) {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree} {τ : NFTerm} {M : Letter} (hM : τ.A = some M)
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (fr₁ : s.fringes (s.S.right d) = []) (fr₂ : s.fringes (s.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈ s.whites)
    (hg : GenMap τ.word (s.legWord (stackFirst psx ++ stackFirst psy)) τ.J) (hB : ∀ N ∈ τ.B, bank true N)
    (hA : ∀ N ∈ τ.A, bank false N) {a₁ a₂ : ℕ} (hn : VacNames s M a₁ a₂) :
    ∃ (s' : OState D) (D₅ : List ℕ → ℂ), s' = s.vacNext Kt.dim vac d dsy psy resty τ M a₁ a₂ ∧
      D₅ = insertLeg (stackFirst psx ++ stackFirst psy).length (wbVacMap Kt.dim vac τ) ∧
      OpenInv Kt letters decs PM s' ∧
      (∀ m₁ m₂, s.value Kt m₁ m₂ = s'.value Kt m₁ m₂) ∧ s'.base = s.base ∧ s'.blacks = s.blacks ∧
      s'.cname = s.cname ∧ s'.fringes = s.fringes ∧
      (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
        (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s'.verts ∧
      (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
        (stackOn (psy ++ [([M], [a₁], [a₂])]) (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈
        s'.verts ∧
      (⟨[facePerm s.S d, d], D₅⟩ : WRec D) ∈ s'.whites ∧
      ∀ l : List ℕ, l.length = (stackFirst psx ++ stackFirst psy).length + 1 →
        D₅ l = diskTerm Kt.dim vac τ (stackFirst psx ++ stackFirst psy).length l := by
  have inv := hs.inv
  have hbank : bank false M := hA M (by rw [hM]; rfl)
  obtain ⟨sx, sy, hread⟩ := h.clear_reading inv hw hx hy fr₁ fr₂
  -- fresh names
  set avoid := s.legs ++ (Finset.univ : Finset D).toList.flatMap fun e => intervalLegs (s.fringes e) with havoid
  obtain ⟨ha₁, hl₁, ha₂, hl₂⟩ := hn
  have ha₁l : a₁ ∉ s.legs := fun hm => ha₁ (List.mem_append_left _ hm)
  have ha₂l : a₂ ∉ s.legs := fun hm => ha₂ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hne : a₁ ≠ a₂ := fun e => ha₂ (e ▸ List.mem_cons_self)
  have hfr : ∀ (a : ℕ), a ∉ avoid → ∀ e, a ∉ intervalLegs (s.fringes e) := fun a ha e hm =>
    ha (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hm⟩))
  -- the disk
  have hdisk : ∀ wd ∈ s.whites, d ∈ wd.ds → wd = ⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ := fun wd hwd hd =>
    inv.white_eq_of_mem hwd hw hd (by simp)
  have hrl : s.S.right (s.S.left (s.S.left⁻¹ (s.S.right d))) = d := by
    rw [left_left_inv, s.C.pairInvolutive]
  -- the record of `y`
  have hpp := listSplit_spec hy
  set pre := (listSplit s.verts (s.wbRecQ d dsy psy resty)).1 with hpre
  set post := (listSplit s.verts (s.wbRecQ d dsy psy resty)).2 with hpost
  set n := (stackFirst psx ++ stackFirst psy).length with hn
  set Φd : List ℕ → ℕ → ℂ := fun l a =>
    sumOver Kt.dim τ.B.toList fun b => τ.J l (b ++ [a]) * vacProd vac τ.B.toList b with hΦd
  -- the reading of the disk after the vacuum step
  have hkb₁ : s.S.left (s.S.left⁻¹ (s.S.right d)) = s.S.right d := left_left_inv s _
  have hneq₁ : s.S.left⁻¹ d ≠ s.S.left⁻¹ (s.S.left⁻¹ (s.S.right d)) := by
    intro e
    have := congrArg s.C.shore e
    simp only [shore_left_inv] at this
    rw [h.shoreL, h.shore_b] at this
    exact absurd this (by decide)
  have hneq₂ : s.S.left⁻¹ d ≠ s.S.right d := by
    intro e
    have := congrArg s.C.shore e
    rw [shore_left_inv, h.shore_b, h.shoreL] at this
    exact absurd this (by decide)
  have hneq₃ : s.S.right d ≠ s.S.left⁻¹ (s.S.left⁻¹ (s.S.right d)) := by
    intro e
    have e' : s.S.left (s.S.left (s.S.right d)) = s.S.right d := by
      conv_lhs => rw [e]
      simp only [left_left_inv]
    rw [WBAt.right_eq s d] at e'
    simp only [left_left_inv] at e'
    apply h.left_left_phi_ne
    rw [e', left_left_inv]
  have hread₁ : (s.vacExit₁ pre post (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
      (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
      (s.S.left⁻¹ (s.S.right d)) M a₁ a₂).deco.reading [facePerm s.S d, d] =
      (stackFirst psx ++ stackFirst psy ++ [a₁]).map Sum.inl := by
    rw [Deco.reading_pair]
    have e₁ : (s.vacExit₁ pre post (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
        (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
        (s.S.left⁻¹ (s.S.right d)) M a₁ a₂).deco = ⟨s.S.right, s.C.shore, s.cname,
          s.vacSeg (s.S.left⁻¹ (s.S.right d)) a₁ a₂, s.fringes⟩ := rfl
    rw [e₁]
    simp only [Deco.fringeLegs, h.right_phi, fr₁, fr₂, List.flatMap_nil, List.map_nil, List.nil_append]
    unfold OState.vacSeg
    rw [hkb₁, Function.update_of_ne hneq₁, Function.update_of_ne hneq₂, Function.update_of_ne hneq₃,
      Function.update_self, sx, sy]
    simp
  have hlegs₁ : itemLegs ((s.vacExit₁ pre post (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
      (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
      (s.S.left⁻¹ (s.S.right d)) M a₁ a₂).deco.reading [facePerm s.S d, d]) =
      stackFirst psx ++ stackFirst psy ++ [a₁] := by
    rw [hread₁]
    exact itemLegs_map_inl _
  have hold : ∀ m ∈ stackFirst psx ++ stackFirst psy, m ∈ s.legs := by
    intro m hm
    refine inv.reading_legs (L := [facePerm s.S d, d]) (List.mem_append_left _ (List.mem_map_of_mem hw)) m ?_
    rw [hread, itemLegs_map_inl]
    exact hm
  have hidx : (stackFirst psx ++ stackFirst psy ++ [a₁]).idxOf a₁ = n :=
    idxOf_append_singleton _ fun hm => ha₁l (hold a₁ hm)
  have hYw : s.legWord (stackFirst psx ++ stackFirst psy ++ [a₁]) =
      s.legWord (stackFirst psx ++ stackFirst psy) ++ τ.A.toList.map fun N => (N.1, !N.2) := by
    rw [hM]
    simp only [OState.legWord, List.map_append, List.map_singleton, hl₁, Option.toList, flipLetter, SymPlGH.Record.Direct.dualLetter]
  -- the data of the vacuum step
  have dat : VacData Kt letters PM vac s pre post (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
      (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
      (s.S.left⁻¹ (s.S.right d)) M a₁ a₂ Φd := {
    verts := hpp
    mem := by simp
    black := h.black_kb
    disk := ⟨_, hw, by rw [hrl]; simp⟩
    apart := fun wd hwd hd => by
      rw [hrl] at hd
      rw [hdisk wd hwd hd]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := congrArg (fun z => s.S.left (s.S.left z)) e
        simp only [left_left_inv] at this
        rw [WBAt.right_eq s d, left_left_inv] at this
        exact h.left_left_phi_ne this.symm
      · have := congrArg s.C.shore e
        rw [h.shore_kb, h.shoreL] at this
        exact absurd this (by decide)
    disk_old := fun wd hwd hd l => by
      rw [hrl] at hd
      rw [hdisk wd hwd hd]
      exact NFTerm.state_some τ hM l
    disk_plane := fun wd hwd hd => by
      rw [hrl] at hd
      rw [hdisk wd hwd hd]
      dsimp only
      rw [hlegs₁, hidx]
      have hE := wl.emitL _ τ hg hB hA 1
      rw [← hYw] at hE
      refine PM.ext hE fun l hl => ?_
      have hlen : l.length = n + 1 := by
        rw [hl.length, List.length_map, hn, List.length_append, List.length_append, List.length_singleton]
      have hlY : (s.legWord (stackFirst psx ++ stackFirst psy)).length = n := by
        show (List.map s.ltr _).length = n
        rw [List.length_map]
      simp only [emittedState, insertLeg, one_mul, hΦd, hlY]
      have e₁ : l.take n ++ l.drop (n + 1) = l.take n := by
        rw [List.drop_of_length_le (by omega), List.append_nil]
      have e₂ : l.drop n = [l.getD n 0] := by
        have hlt : n < l.length := by omega
        rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega), List.getD_eq_getElem _ _ hlt]
      rw [e₁, e₂]
    vac_plane := wl.vacPlane false M hbank
    letter := bank_letter laws wl.fold hbank
    ltr₁ := hl₁
    ltr₂ := hl₂
    ne := hne
    fresh₁ := ha₁l
    fresh₂ := ha₂l
    fringe₁ := hfr a₁ ha₁
    fringe₂ := hfr a₂ fun hm => ha₂ (List.mem_cons_of_mem _ hm) }
  -- the state after the vacuum step
  have hshore : bank (!s.C.shore (facePerm s.S d)) M := by rw [h.shore_phi]; exact hbank
  refine ⟨s.vacExit pre post (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
      (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
      (s.S.left⁻¹ (s.S.right d)) M a₁ a₂ Φd vac, insertLeg n Φd, rfl, rfl,
    ⟨inv.vacExit dat, OState.MarksOnce.vacExit inv dat hs.marks, hs.roots.vacExit vac pre post _ _ _ _ M a₁ a₂ Φd,
      hs.supply⟩, OState.value_vacExit_opp inv dat wl.vacOpp hshore, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show _ ∈ pre ++ _ :: post
    have hx' := hx
    rw [hpp] at hx'
    refine mem_split_of_mem (mem_of_mem_split hx' fun e => ?_)
    have := congrArg VRec.root e
    exact h.phi_ne this.symm
  · show _ ∈ pre ++ (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy,
      s.vacTree (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
        (s.S.left⁻¹ (s.S.right d)) M a₁ a₂⟩ : VRec D) :: post
    have hk' : s.cname (s.S.left⁻¹ (s.S.right d)) ∉ (CForest.ofList resty).leaves := by
      have hnd := inv.leaves_nodup
      rw [hpp, List.flatMap_append, List.flatMap_cons] at hnd
      have h' := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
      simp only [CTree.leaves, CForest.ofList, CForest.leaves, leaves_stackOn, List.singleton_append] at h'
      exact (List.nodup_cons.mp h').1
    have et : s.vacTree (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
        (s.S.left⁻¹ (s.S.right d)) M a₁ a₂ = .copy (CForest.ofList
          (stackOn (psy ++ [([M], [a₁], [a₂])]) (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)) := by
      show CTree.copy ((CForest.ofList (stackOn psy (.leaf (s.cname _)) :: resty)).substAt _ _) = _
      simp only [CForest.ofList, CForest.substAt, stackOn_substAt, CForest.substAt_of_not_mem _ _ _ hk',
        stackOn_append, stackOn]
    rw [et]
    exact List.mem_append_right _ List.mem_cons_self
  · show _ ∈ s.whites.map fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac
      (itemLegs ((s.vacExit₁ pre post _ _ _ _ M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)
    have hm := List.mem_map_of_mem (f := fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac (itemLegs ((s.vacExit₁ pre post
      (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy)
      (.copy (CForest.ofList (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty)))
      (s.S.left⁻¹ (s.S.right d)) M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)) hw
    have hv : OState.vacMap M a₁ a₂ Φd vac (stackFirst psx ++ stackFirst psy ++ [a₁]) (τ.state Kt.dim vac) =
        insertLeg n Φd := by
      unfold OState.vacMap
      rw [ite_eq_left (by simp), hidx]
    simp only [hlegs₁, hv] at hm
    exact hm
  · intro l hl
    simp only [insertLeg, diskTerm, hΦd]
    have e₁ : l.take n ++ l.drop (n + 1) = l.take n := by
      rw [List.drop_of_length_le (by omega), List.append_nil]
    have e₂ : l.drop n = [l.getD n 0] := by
      have hlt : n < l.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega), List.getD_eq_getElem _ _ hlt]
    rw [e₁, e₂]

end Vac

section VacCor

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
  {s : OState D} {d : D}

/-- **The vacuum of the `L` current of a term leaves the disk**: with the disk of a cleared
white bigon reading the state of a term `J(ω_B ⊗ ω_A)` with `A = M`, the strip of `[M]` joins the stack of the deleted
`Q`, the disk reads `J(ω_B ⊗ I_M)` on its reading followed by the new leg, and the invariant, the value, the marks,
the map, the names of the corners, the black faces and the fringes are kept. -/
theorem WBAt.vacTerm (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    (hs : OpenInv Kt letters decs PM s) (h : WBAt s d) {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree} {τ : NFTerm} {M : Letter} (hM : τ.A = some M)
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (fr₁ : s.fringes (s.S.right d) = []) (fr₂ : s.fringes (s.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈ s.whites)
    (hg : GenMap τ.word (s.legWord (stackFirst psx ++ stackFirst psy)) τ.J) (hB : ∀ N ∈ τ.B, bank true N)
    (hA : ∀ N ∈ τ.A, bank false N) :
    ∃ (s' : OState D) (a₁ a₂ : ℕ) (D₅ : List ℕ → ℂ), OpenInv Kt letters decs PM s' ∧
      (∀ m₁ m₂, s.value Kt m₁ m₂ = s'.value Kt m₁ m₂) ∧ s'.base = s.base ∧ s'.blacks = s.blacks ∧
      s'.cname = s.cname ∧ s'.fringes = s.fringes ∧
      (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
        (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s'.verts ∧
      (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
        (stackOn (psy ++ [([M], [a₁], [a₂])]) (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈
        s'.verts ∧
      (⟨[facePerm s.S d, d], D₅⟩ : WRec D) ∈ s'.whites ∧
      ∀ l : List ℕ, l.length = (stackFirst psx ++ stackFirst psy).length + 1 →
        D₅ l = diskTerm Kt.dim vac τ (stackFirst psx ++ stackFirst psy).length l :=
  let ⟨s', D₅, _, _, h'⟩ := h.vacNext_spec laws wl hs hM hx hy fr₁ fr₂ hw hg hB hA (VacNames.of_supply hs.supply M)
  ⟨s', _, _, D₅, h'⟩

end VacCor

end SymPlGH.Decision.Even.Open
