module

public import SymPlGH.Paper.Section14PlusDetachedSubInv
public import SymPlGH.Paper.Section14PlusDetachedEqSplit
public import SymPlGH.Paper.Section14PlusDetachedEqImg

/-!
# The entries and the places of the two further subtrees at an equality tensor (Section 14.10, Lemma 14.47)

The entries of the letters of a part of the expansion of a subtree read at the disc of the part
(`detSubEntries`) are entries of the whole read at the disc of the whole, under the path of the part, when the letters
of the whole read there are those of the part with the path in front (`detSubEntries_under`). At an equality tensor,
the disc after the cups placed later is its inner image with cups around it, and the inner image is the local tensor
and the discs of the two further subtrees with their own histories at their places in the disc of the root
(`Record.eqLink_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program

/-- The entries read through an index, with the range of their letters. -/
theorem idxEntries_one_range {o nLeaves bound : ℕ} {idx : ℕ × ℕ → Option ℕ} {tgt : ℕ → List Step × ℕ × ℕ}
    {e : LetterEntry} (he : e ∈ idxEntries o nLeaves bound idx tgt) :
    ∃ x j, o ≤ x.1 ∧ x.1 < o + nLeaves ∧ x.2 < bound ∧ idx x = some j ∧
      e = partL (tgt j).1 x.1 (.ext rotOneTag [x.2, (tgt j).2.1, (tgt j).2.2]) := by
  unfold idxEntries at he
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp', hp⟩ := List.mem_filterMap.mp hp
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨(o + a, p), j, by simp, by simp at ha; simp; omega, List.mem_range.mp hp', hj, rfl⟩

theorem letterBound_comp (ws : WordProgram) (a b : CExpr P.R.signature) :
    letterBound ws (.comp a b) = letterBound ws a + letterBound ws b := by
  unfold letterBound
  rw [leavesFrom, List.map_append, List.sum_append, leavesFrom_offShift b (0 + leafCount a) 0, List.map_map]
  rfl

theorem letterBound_tensor (ws : WordProgram) (a b : CExpr P.R.signature) :
    letterBound ws (.tensor a b) = letterBound ws a + letterBound ws b := by
  unfold letterBound
  rw [leavesFrom, List.map_append, List.sum_append, leavesFrom_offShift b (0 + leafCount a) 0, List.map_map]
  rfl

/-- **The entries of a part are entries of the whole under its path.** -/
theorem detSubEntries_under {tm tc : CExpr P.R.signature} {D Dc : Disc Letter (Section14Composite.Piece P)}
    {oT oc : ℕ} {im imc : ℕ × ℕ → Option DImg} (pre : List Step)
    (hlo : oT ≤ oc) (hhi : oc + leafCount tc ≤ oT + leafCount tm)
    (hbound : letterBound (𝐖) tc ≤ letterBound (𝐖) tm)
    (him : ∀ x : ℕ × ℕ, oc ≤ x.1 → x.1 < oc + leafCount tc → im x = (imc x).map (dimgPre pre))
    (hsub : ∀ p, (D.term (𝐊)).sub (pre ++ p) = (Dc.term (𝐊)).sub p) :
    ∀ e ∈ detSubEntries Cat r tc Dc oc imc, UnderE pre e (detSubEntries Cat r tm D oT im) := by
  intro e he
  unfold detSubEntries at he
  obtain ⟨x, jj, hx1, hx2, hx3, hidx, rfl⟩ := idxEntries_one_range he
  obtain ⟨dI, hdI, hjj⟩ := Option.map_eq_some_iff.mp hidx
  subst hjj
  have hunp : Nat.unpair (Nat.pair x.1 x.2) = x := by simp
  obtain ⟨hcx, hat⟩ := Option.filter_eq_some_iff.mp hdI
  have hpar : (im x).filter (fun dI => isAtomB ((D.term (𝐊)).sub dI.1)) = some (dimgPre pre dI) := by
    rw [him x hx1 hx2, hcx]
    simp [Option.filter, dimgPre, hsub, hat]
  have hmem := idxEntries_mem (o := oT) (nLeaves := leafCount tm) (bound := letterBound (𝐖) tm)
    (idx := fun x => ((im x).filter fun dI => isAtomB ((D.term (𝐊)).sub dI.1)).map fun _ => Nat.pair x.1 x.2)
    (tgt := fun j => (((im (Nat.unpair j)).filter fun dI => isAtomB ((D.term (𝐊)).sub dI.1))).getD ([], 0, 0))
    (x := x) (j := Nat.pair x.1 x.2) (by rw [hpar]; rfl) (by omega) (by omega) (by omega)
  refine ⟨_, hmem, ?_, rfl, ?_⟩
  · simp [partL, hunp, hpar, hdI, dimgPre]
  · simp [partL, hunp, hpar, hdI, dimgPre]

/-- **The disc of an equality tensor at its place in the disc of the root**: after the cups placed later it is its inner
image with cups around it, the inner image being the local tensor and the discs of the two further subtrees with their
own histories at their places, the places of the front moved by the two maps side by side through the cups around. -/
theorem Record.eqLink_split {s : Bool} {dup : CExpr P.R.signature} {Dr Dt : Disc Letter (Section14Composite.Piece P)}
    {Ed Er Et : List LetterEntry} (hEr : ∀ e ∈ Er, UnderE [Step.compR, Step.tens_l] e Ed)
    (hEt : ∀ e ∈ Et, UnderE [Step.compR, Step.tens_r, Step.tens_l] e Ed)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DetSubLink Cat K r leg cands ext Δr (eqDisc Cat r.program s dup Dr Dt) Ed Pth F σ E') :
    ∃ (Wp : List Step) (sW : ℕ → ℕ) (Fa Fb : Disc Letter (Section14Composite.Piece P)) (τa τb : ℕ → ℕ)
      (Ea Eb : List LetterEntry),
      EndWrap (𝐊) (eqDisc Cat r.program s dup Fa Fb) F Wp sW ∧
      (∀ k < (Dr.front (𝐊)).length + (Dt.front (𝐊)).length,
        σ k = sW (tensorσ (Dr.front (𝐊)).length (Fa.front (𝐊)).length τa τb k)) ∧
      Record.DetSubLink Cat K r leg cands ext Δr Dr Er (Pth ++ Wp ++ [Step.compR, Step.tens_l]) Fa τa Ea ∧
      Record.DetSubLink Cat K r leg cands ext Δr Dt Et (Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l]) Fb τb Eb := by
  obtain ⟨hF, hh, hroot⟩ := hlink
  obtain ⟨G, EG, Wp, sW, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨Fa, Fb, τa, τb, Ea, Eb, rfl, hA, hB, hτ, hEa, hEb⟩ := DiscInnerE.twoS hEr hEt hin
  have hfr : ((eqDisc Cat r.program s dup Dr Dt).front (𝐊)).length = (Dr.front (𝐊)).length + (Dt.front (𝐊)).length :=
    front_twoS _ _ _ _
  have hFG := FamDiscAt.trans' hF hw.famDiscAt
  refine ⟨Wp, sW, Fa, Fb, τa, τb, Ea, Eb, hw, fun k hk => by rw [hσ k (by rw [hfr]; exact hk), hτ k], ⟨?_, hA, ?_⟩,
    ⟨?_, hB, ?_⟩⟩
  · have := FamDiscAt.trans' hFG (.bodyL (.disc (.self (d := Fa))))
    simpa [List.append_assoc] using this
  · intro e he; exact underE_trans3 (hEa e he) hEG hroot
  · have := FamDiscAt.trans' hFG (.bodyL (.discR (.disc (.self (d := Fb)))))
    simpa [List.append_assoc] using this
  · intro e he; exact underE_trans3 (hEb e he) hEG hroot

end SymPlGH.Paper.Section14Record
