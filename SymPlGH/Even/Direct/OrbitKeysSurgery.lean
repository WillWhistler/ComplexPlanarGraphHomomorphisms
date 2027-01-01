module

public import SymPlGH.Even.Direct.BandMarkOne
public import SymPlGH.Even.Direct.OrbitKeysCut

/-!
# The band system of the doubled ends cut at letters

Lemma 14.34 (a circle inside an owner has a chosen start at a cut) and
Lemma 14.34 (the interval calculation on the doubled ends; the positions are computed from the finished diagram).

A coordinate is marked keeping the other marks: isolated, and the mark of its band set (`markKeep`, `markKeep_spec`).
A letter is cut on the band system of the doubled ends by crossing the two states of its ends of the kind of the letter
and marking them (`cutLetter`, `cutLetter_spec`): each goes where the other went, which is the other end of the letter
under the cut partners. Folding the cuts of a list of letters over the band system of the doubled ends gives a band
system whose permutation is the step of the doubled ends with the partners cut at the letters and whose marks are the
missing partners (`cutSys`, `cutSys_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands

/-! ## One coordinate marked, the other marks kept -/

/-- **A coordinate marked**: isolated, and the mark of its band set. -/
def markKeep (S : System Bool) (c : ℕ) : System Bool :=
  (S.isolate c).1.setMarks (fun k => decide (k = (S.isolate c).2)) true

/-- **Marking a coordinate keeps the system and the other marks.** -/
theorem markKeep_spec {S : System Bool} (hS : S.WF) {c : ℕ} (hc : c < S.size) :
    (markKeep S c).WF ∧ (markKeep S c).size = S.size ∧ (∀ y < S.size, (markKeep S c).perm y = S.perm y) ∧
      ∀ y < S.size, (markKeep S c).markAt y = if y = c then true else S.markAt y := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := System.isolate_spec hS hc
  set I := S.isolate c with hI
  obtain ⟨m1, m2, m3, m4⟩ := System.setMarks_spec i1 (fun k => decide (k = I.2)) true
  have hdef : markKeep S c = I.1.setMarks (fun k => decide (k = I.2)) true := rfl
  rw [← hdef] at m1 m2 m3 m4
  refine ⟨m1, by rw [m2, i2], fun y hy => by rw [m3, i3 y hy], fun z hz => ?_⟩
  have hz1 : z < I.1.size := by rw [i2]; exact hz
  obtain ⟨j, hj, t, ht, hzj⟩ := System.exists_src i1 hz1
  have hcI : I.1.bandAt c = some I.2 := by
    have h2 := System.bandAt_srcStart_add i1 i5 (show 0 < I.1.lenOf I.2 by rw [i6]; omega)
    rwa [Nat.add_zero, i7] at h2
  rw [m4 z, ← hzj, System.bandAt_srcStart_add i1 hj ht]
  by_cases hjI : j = I.2
  · subst hjI
    have ht0 : t = 0 := by rw [i6] at ht; omega
    subst ht0
    have hlt : I.2 < I.1.bands.length := System.lt_length_of_pos (i1.pos _ hj)
    have hfn : I.1.fnOf I.2 = some (I.1.bands[I.2].2.2) := by
      unfold System.fnOf
      rw [List.getElem?_eq_getElem hlt]
      rfl
    simp only [decide_true, ↓reduceIte, hfn, Option.map_some, Option.getD_some, Nat.add_zero, i7]
  · have hzc : I.1.srcStart j + t ≠ c := by
      intro e
      have h1 := System.bandAt_srcStart_add i1 hj ht
      rw [e, hcI] at h1
      exact hjI (Option.some.inj h1).symm
    simp only [hjI, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right hzc]
    exact i4 _ (by rw [hzj]; exact hz)

/-! ## A letter cut -/

/-- **A letter cut on a band system**: the two states of its ends of the kind of the letter crossed and marked. -/
def cutLetter (S : System Bool) (c₁ c₂ : ℕ) : System Bool := markKeep (markKeep (S.crossTwo c₁ c₂) c₁) c₂

/-- **Cutting a letter**: each of the two coordinates goes where the other went and is marked, the other coordinates
keep their images and marks. -/
theorem cutLetter_spec {S : System Bool} (hS : S.WF) {c₁ c₂ : ℕ} (h₁ : c₁ < S.size) (h₂ : c₂ < S.size)
    (hne : c₁ ≠ c₂) :
    (cutLetter S c₁ c₂).WF ∧ (cutLetter S c₁ c₂).size = S.size ∧
      (cutLetter S c₁ c₂).perm c₁ = S.perm c₂ ∧ (cutLetter S c₁ c₂).perm c₂ = S.perm c₁ ∧
      (∀ y < S.size, y ≠ c₁ → y ≠ c₂ → (cutLetter S c₁ c₂).perm y = S.perm y) ∧
      (∀ y < S.size, (cutLetter S c₁ c₂).markAt y = if y = c₁ ∨ y = c₂ then true else S.markAt y) := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := System.crossTwo_spec hS h₁ h₂ hne
  set X := S.crossTwo c₁ c₂ with hX
  obtain ⟨a1, a2, a3, a4⟩ := markKeep_spec x1 (by rw [x2]; exact h₁)
  set A := markKeep X c₁ with hA
  obtain ⟨b1, b2, b3, b4⟩ := markKeep_spec a1 (by rw [a2, x2]; exact h₂)
  have hdef : cutLetter S c₁ c₂ = markKeep A c₂ := rfl
  rw [← hdef] at b1 b2 b3 b4
  have hsz : (cutLetter S c₁ c₂).size = S.size := by rw [b2, a2, x2]
  have hp : ∀ y < S.size, (cutLetter S c₁ c₂).perm y = X.perm y := by
    intro y hy
    rw [b3 y (by rw [a2, x2]; exact hy), a3 y (by rw [x2]; exact hy)]
  refine ⟨b1, hsz, by rw [hp c₁ h₁, x3], by rw [hp c₂ h₂, x4], fun y hy hy1 hy2 => by rw [hp y hy, x5 y hy hy1 hy2],
    fun y hy => ?_⟩
  rw [b4 y (by rw [a2, x2]; exact hy), a4 y (by rw [x2]; exact hy), x6 y hy]
  by_cases e1 : y = c₁
  · simp [e1]
  · by_cases e2 : y = c₂
    · simp [e2]
    · simp [e1, e2]

/-! ## The band system cut at a list of letters -/

section Cut

variable {W : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {R : SymPlGH.Record.Direct.Expr}

/-- **The band system of the doubled ends of a recipe cut at a list of letters**, with no letter set apart. -/
def cutSys (W : WordProgram) (TP : TablePieces listOne tsrc) (R : SymPlGH.Record.Direct.Expr)
    (cuts : List (ℕ × ℕ)) : System Bool :=
  cuts.foldl (fun S c => cutLetter S (Expr.stateCoord W noRail R ((c, false), true))
    (Expr.stateCoord W noRail R ((c, true), true))) (Expr.endBands W noRail TP R)

/-- The cut system with one more cut cuts the letter of that cut. -/
theorem cutSys_append (TP : TablePieces listOne tsrc) (cuts : List (ℕ × ℕ)) (c : ℕ × ℕ) :
    cutSys W TP R (cuts ++ [c]) = cutLetter (cutSys W TP R cuts) (Expr.stateCoord W noRail R ((c, false), true))
      (Expr.stateCoord W noRail R ((c, true), true)) := by
  simp [cutSys, List.foldl_append]

/-- The partners cut at one more letter are the partners cut before, except at that letter. -/
theorem cutPartner_snoc (cuts : List (ℕ × ℕ)) (c : ℕ × ℕ) (u : Bool) (e : (ℕ × ℕ) × Bool) :
    Expr.cutPartner W listOne tsrc (· ∈ cuts ++ [c]) R u e =
      if u = true ∧ e.1 = c then none else Expr.cutPartner W listOne tsrc (· ∈ cuts) R u e := by
  unfold Expr.cutPartner
  cases u
  · simp
  · by_cases h : e.1 = c
    · simp [h]
    · simp [h]

/-- With no cut the partners are those of the recipe. -/
theorem cutPartner_nil (u : Bool) (e : (ℕ × ℕ) × Bool) :
    Expr.cutPartner W listOne tsrc (· ∈ ([] : List (ℕ × ℕ))) R u e = Expr.endPartner W listOne tsrc R u e := by
  unfold Expr.cutPartner Expr.endPartner
  cases u <;> simp

/-- Without rails, an end is off the rails exactly when it is at a position of the recipe. -/
theorem offRailEnd_noRail {e : (ℕ × ℕ) × Bool} : Expr.OffRailEnd W noRail R e ↔ e.1 ∈ Expr.positions W R :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- **The band system cut at a list of letters of the recipe without repetitions** is well formed, of size `4R`, its
permutation is conjugate by the numbering to the step of the doubled ends with the partners cut at the letters, and a
number is marked exactly when its state has no cut partner of its kind. -/
theorem cutSys_spec (TP : TablePieces listOne tsrc) (hR : R.CircleTyped W listOne tsrc) :
    ∀ (cuts : List (ℕ × ℕ)), cuts.Nodup → (∀ c ∈ cuts, c ∈ Expr.positions W R) →
      (cutSys W TP R cuts).WF ∧ (cutSys W TP R cuts).size = 4 * (Expr.retained W noRail R).length ∧
        ∀ s : ((ℕ × ℕ) × Bool) × Bool, Expr.OffRailEnd W noRail R s.1 →
          (cutSys W TP R cuts).perm (Expr.stateCoord W noRail R s) =
              Expr.stateCoord W noRail R (endStep (Expr.cutPartner W listOne tsrc (· ∈ cuts) R) s) ∧
            ((cutSys W TP R cuts).markAt (Expr.stateCoord W noRail R s) = true ↔
              Expr.cutPartner W listOne tsrc (· ∈ cuts) R s.2 s.1 = none) := by
  intro cuts
  induction cuts using List.reverseRecOn with
  | nil =>
      intro _ _
      obtain ⟨h1, h2, h3⟩ := Expr.endBands_spec (TP := TP) (rail := noRail) hR (fun _ => rfl)
      refine ⟨h1, h2, fun s hs => ?_⟩
      have hP : Expr.cutPartner W listOne tsrc (· ∈ ([] : List (ℕ × ℕ))) R = Expr.endPartner W listOne tsrc R := by
        funext u e
        exact cutPartner_nil u e
      rw [hP]
      exact h3 s hs
  | append_singleton cuts c ih =>
      intro hnd hpos
      have hnd' : cuts.Nodup := (List.nodup_append.mp hnd).1
      have hc : c ∉ cuts := fun h => (List.nodup_append.mp hnd).2.2 c h c (List.mem_singleton_self c) rfl
      have hcp : c ∈ Expr.positions W R := hpos c (List.mem_append_right _ (List.mem_singleton_self c))
      obtain ⟨s1, s2, s3⟩ := ih hnd' fun d hd => hpos d (List.mem_append_left _ hd)
      set S := cutSys W TP R cuts with hSdef
      have hret : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions W R → e.1 ∈ Expr.retained W noRail R := by
        intro e he
        rwa [retained_noRail]
      set c₁ := Expr.stateCoord W noRail R ((c, false), true) with hc₁
      set c₂ := Expr.stateCoord W noRail R ((c, true), true) with hc₂
      have hlt : ∀ s : ((ℕ × ℕ) × Bool) × Bool, s.1.1 ∈ Expr.positions W R →
          Expr.stateCoord W noRail R s < S.size := by
        intro s hs
        rw [s2]
        exact Expr.stateCoord_lt (hret hs)
      have h₁ : c₁ < S.size := hlt _ hcp
      have h₂ : c₂ < S.size := hlt _ hcp
      have hne : c₁ ≠ c₂ := by
        intro e
        have := Expr.stateCoord_inj (hret hcp) (hret hcp) e
        simp at this
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := cutLetter_spec s1 h₁ h₂ hne
      rw [← cutSys_append] at t1 t2 t3 t4 t5 t6
      refine ⟨t1, by rw [t2, s2], fun s hs => ?_⟩
      have hs' : s.1.1 ∈ Expr.positions W R := hs.1
      have hsS := hlt s hs'
      obtain ⟨⟨z, b⟩, u⟩ := s
      by_cases hzc : z = c ∧ u = true
      · obtain ⟨rfl, rfl⟩ := hzc
        have hPn : Expr.cutPartner W listOne tsrc (· ∈ cuts ++ [z]) R true (z, b) = none := by
          rw [cutPartner_snoc]
          simp
        have hPo : Expr.cutPartner W listOne tsrc (· ∈ cuts) R true (z, !b) = some (z, b) := by
          simp [Expr.cutPartner, hc]
        refine ⟨?_, ?_⟩
        · -- the state goes where the state of the other end went: the end itself, of the other kind
          have hstep : endStep (Expr.cutPartner W listOne tsrc (· ∈ cuts ++ [z]) R) ((z, b), true) =
              ((z, b), false) := by
            simp only [endStep]
            rw [hPn]
            rfl
          rw [hstep]
          have hother := (s3 ((z, !b), true) ⟨hcp, rfl⟩).1
          have hstep' : endStep (Expr.cutPartner W listOne tsrc (· ∈ cuts) R) ((z, !b), true) = ((z, b), false) := by
            simp [endStep, hPo]
          rw [hstep'] at hother
          cases b
          · rw [t3]
            exact hother
          · rw [t4]
            exact hother
        · rw [t6 _ hsS, hPn]
          cases b <;> simp [hc₁, hc₂]
      · have hne1 : Expr.stateCoord W noRail R ((z, b), u) ≠ c₁ := by
          intro e
          have := Expr.stateCoord_inj (hret hs') (hret hcp) e
          simp only [Prod.mk.injEq] at this
          exact hzc ⟨this.1.1, this.2⟩
        have hne2 : Expr.stateCoord W noRail R ((z, b), u) ≠ c₂ := by
          intro e
          have := Expr.stateCoord_inj (hret hs') (hret hcp) e
          simp only [Prod.mk.injEq] at this
          exact hzc ⟨this.1.1, this.2⟩
        have hP : Expr.cutPartner W listOne tsrc (· ∈ cuts ++ [c]) R u (z, b) =
            Expr.cutPartner W listOne tsrc (· ∈ cuts) R u (z, b) := by
          rw [cutPartner_snoc]
          rw [ite_eq_right (by intro h; exact hzc ⟨h.2, h.1⟩)]
        have hst : endStep (Expr.cutPartner W listOne tsrc (· ∈ cuts ++ [c]) R) ((z, b), u) =
            endStep (Expr.cutPartner W listOne tsrc (· ∈ cuts) R) ((z, b), u) := by
          simp only [endStep, hP]
        refine ⟨by rw [t5 _ hsS hne1 hne2, hst]; exact (s3 _ hs).1, ?_⟩
        rw [t6 _ hsS, ite_eq_right (by rintro (h | h) <;> contradiction), hP]
        exact (s3 _ hs).2

end Cut

end SymPlGH.Record.Direct.OrbitKeys
