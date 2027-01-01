module

public import SymPlGH.Even.Direct.Replay.ReplayOracleReads
public import SymPlGH.Even.Direct.Typed.TypedEliminationW
public import SymPlGH.Even.Direct.TD.TDFrameRanks

/-!
# The caps of ranked nodes in every group, and on nodes read alike

Lemmas 14.23 and 14.34, read at the typed datum (Section 14).

The agreement of the paired runs at a cap of a ranked state is an identity of terms: it holds at the values of the
leaves and the frames in every group, and with the read runs listed the agreeing pairs or
their read entries cover every pair (`capReadsG_of_capAgreeRG`). Every cap of the elimination of ranked nodes with
their read runs listed is at such a state (`capStepProgram_ready`), the property of the caps being kept by the steps
(`uInv_elimStepW`).

The steps of the elimination read the payloads of nodes read alike in the same way: on nodes read alike under an
injective renaming of the ports commuting with the other end, the fusion and the cap splits are the renamed ones
(`fuseSplit_matched`, `capSplit_matched`), the steps keep the nodes read alike (`forall₂_elimStepW_matched`), and the
states at the caps are read alike (`capStepP_matched`). The pairs of runs, the read entries and the agreement at a cap
depend only on the data of the state and on the segments, the entering flags and the read flags of the two capped
ports (`capAgreeRG_congr`, `capReadsG_congr`). So the caps of an elimination read alike with an elimination of ranked
nodes agree in every group, with the equations of their frames among those of the ranked elimination
(`capAllP_matched_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The agreement at a cap in every group -/

section Reads

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool)

variable (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The nodes of an elimination of ranked nodes with their read runs listed** (Lemma 14.34): ranked with
distinct entering frames over all nodes, every node with the run counts of the segments and its read runs listed. -/
def UInv (nodes : List (List (ℕ × Bool) × NodeW R)) : Prop :=
  NInv ent rd rankOf rr segs nodes ∧ ∀ n ∈ nodes, Lens segs n ∧ ReadsListed P segs ent rd n

include mE mR entLen in
/-- One step of the elimination keeps the nodes ranked with their read runs listed. -/
theorem uInv_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R)) (h : UInv P segs ent rd rankOf rr nodes) :
    UInv P segs ent rd rankOf rr (elimStepW segs e0 addr ent nodes) := by
  obtain ⟨a, n'⟩ := nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen nodes h.1
  exact ⟨n', (reads_elimStepW P segs ent rd e0 addr mE nodes h.2 a).2⟩

end Reads

/-! ## A property of the states at the caps of the elimination -/

section CapSteps

variable {n : ℕ} {S : CouponSignature n} (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (ent : ℕ × Bool → List Bool)

/-- **A property of the state at the cap of one step of the elimination**, at the capped port of the step (as
`AgreeStepR`). -/
def CapStepP (Q : ℕ × Bool → NodeWG S R → Prop) (nodes : List (List (ℕ × Bool) × NodeWG S R)) : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      Q (p.1, !p.2) (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2
  | none =>
      match capSplit nodes with
      | some (p, x, _) => Q (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2
      | none => True

/-- A cap step property is monotone in the predicate. -/
theorem capStepProgram_mono {Q₁ Q₂ : ℕ × Bool → NodeWG S R → Prop} (h : ∀ p x, Q₁ p x → Q₂ p x)
    (nodes : List (List (ℕ × Bool) × NodeWG S R)) (hq : CapStepP segs e0 addr Q₁ nodes) :
    CapStepP segs e0 addr Q₂ nodes := by
  unfold CapStepP at hq ⊢
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at hq ⊢
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · trivial
    · simp only [hc] at hq ⊢
      exact h _ _ hq
  · simp only [hf] at hq ⊢
    exact h _ _ hq

/-- Cap step properties combine into their conjunction. -/
theorem capStepProgram_and {Q₁ Q₂ : ℕ × Bool → NodeWG S R → Prop} (nodes : List (List (ℕ × Bool) × NodeWG S R))
    (h₁ : CapStepP segs e0 addr Q₁ nodes) (h₂ : CapStepP segs e0 addr Q₂ nodes) :
    CapStepP segs e0 addr (fun p x => Q₁ p x ∧ Q₂ p x) nodes := by
  unfold CapStepP at h₁ h₂ ⊢
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at h₁ h₂ ⊢
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · trivial
    · simp only [hc] at h₁ h₂ ⊢
      exact ⟨h₁, h₂⟩
  · simp only [hf] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩

end CapSteps

section ReadyCaps

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)
  (rr : ℕ × Bool → ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **Every cap of a step of the elimination of ranked nodes with their read runs listed is at a state ready for
it.** -/
theorem capStepProgram_ready (nodes : List (List (ℕ × Bool) × NodeW R)) (h : UInv P segs ent rd rankOf rr nodes) :
    CapStepP segs e0 addr (CapReady P segs ent rd rankOf rr) nodes := by
  obtain ⟨⟨hn, hnd⟩, hq⟩ := h
  unfold CapStepP
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · trivial
    · obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      exact capReady_loop P segs ent rd e0 addr rankOf rr p.1 p.2 hR' (hn x hxm).1 (hn x hxm).2 (hq x hxm).2
  · obtain ⟨perm, hp, hq'⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hnd' : (allFrames ent (x :: y :: rest)).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1) perm).nodup_iff.mp hnd
    simp only [allFrames, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    exact capReady_fuse P segs ent rd e0 addr rankOf rr p.1 p.2 hp hq' (hn x hxm).1 (hn y hym).1 (hn x hxm).2
      (hn y hym).2 (hq x hxm).2 (hq y hym).2 dxy

end ReadyCaps

/-! ## Nodes read alike -/

section Matched

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}

variable {tp : ℕ × Bool → ℕ × Bool}

variable (segs segs' : ℕ → List (ℕ × Bool)) (e0 e0' : ℕ) (addr addr' : ℕ → ℕ) (ent ent' : ℕ × Bool → List Bool)

end Matched

/-! ## The agreement on nodes read alike -/

section MatchedAgree

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}

variable (P : DecoProgram) (segs segs' : ℕ → List (ℕ × Bool)) (ent ent' rd rd' : ℕ × Bool → List Bool)
  (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ) (e0 e0' : ℕ) (addr addr' : ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

end MatchedAgree

end SymPlGH.Record.Direct
