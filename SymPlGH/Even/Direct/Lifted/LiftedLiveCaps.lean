module

public import SymPlGH.Even.Direct.Lifted.LiftedAgreeCaps
public import SymPlGH.Even.Direct.TD.TDCapLiveRoute

/-!
# The read entries hold at the caps of the lifted elimination at the typed datum

Lemma 14.34, read at the lifts of Lemmas 14.34 and 14.37.

At a cap state of the lifted elimination ready for the cap, typed at the lifts of its row and with its members reading
only its variables, every read entry of the cap is carried when the carried entries are (`capLiveL_td`, from
`capLiveL_td_at`). So the read entries hold at every cap of an elimination of ranked nodes with their read runs listed
whose cap states are typed at the lifts of the elimination (`liveAllL_td`, as `agreeAllL_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section TDLive

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (ν : ℕ → H)
  (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
variable [RT.PrincipalReaders]

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The read entries hold at a live cap of the lifted elimination at the typed datum** (Lemma 14.34): at a cap state
ready for the cap, typed at the lifts of its row read at `ρ`, its members reading only its variables. -/
theorem capLiveL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (hDL : (𝓡).DualLaw) (d : ℕ)
    (hX : X.letterOf = lo) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hPL : PortLiftsL P 𝓡 outP (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr)
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length)
    {ρ : H} {row : List (ℕ × Bool)} {p' : ℕ × Bool} {x : NodeW R₀}
    (hready : CapReady P segs ent rd rankOf rr p' x)
    (hP : PortsTypedL T X ws st (fun h => (pv h).right) P segs addr ν ρ ((p'.1, !p'.2) :: p' :: row, x))
    (hmv : MemVarsIn ((p'.1, !p'.2) :: p' :: row, x)) :
    CapLiveL P 𝓡 outP (AdmTD hτ outP ν)
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr ent
      (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) ρ row p' x := by
  obtain ⟨-, hrd⟩ := capReady_agree P segs ent rd mE rankOf rr mR entLen (RT.Perms ⋊[actHom hτ.act hτ.mul] H) hready
  obtain ⟨row0, -, hl, -⟩ := hready
  obtain ⟨ms0, ms1, rest, hx, h0, h1⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (segs p'.1).length ∧ ms1.length = (segs p'.1).length := by
    generalize x.2.1 = l at hl ⊢
    rcases hl with _ | ⟨h0, hl'⟩
    rcases hl' with _ | ⟨h1, -⟩
    exact ⟨_, _, _, rfl, h0, h1⟩
  have hl0 : (x.2.1.headD []).length = (segs p'.1).length := by rw [hx]; exact h0
  have hl1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length := by rw [hx]; exact h1
  exact capLiveL_td_at T lo tl loT hτ pv D₀ untyped hcount P κ st d I hDL outP (AdmTD hτ outP ν) _ segs addr ent hPL ρ
    row (capTypedL_of_portsTypedL T lo tl loT hτ pv D₀ untyped hcount P κ st X ws outP segs addr ν hX hout hP hmv hl0
      hl1) hrd hl0 hl1

/-- **The read entries hold at the caps of the lifted elimination at the typed datum** (Lemmas 14.34 and 14.37; as
`agreeAllL_td`). -/
theorem liveAllL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (hDL : (𝓡).DualLaw) (d : ℕ)
    (hX : X.letterOf = lo) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hPL : PortLiftsL P 𝓡 outP (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr)
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R₀)), UInv P segs ent rd rankOf rr nodes →
      (∀ n ∈ nodes, MemVarsIn n) →
      CapPortsAllL T X ws st (fun h => (pv h).right) P segs e0 addr ent ν k nodes →
      (∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k nodes,
        ν q.1 = q.2.1.eval q.2.2 ν) →
      LiveAllL T outP X ws P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) k nodes := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; trivial
  | succ k ih =>
      intro nodes hu hmv hP hsol
      refine (liveAllL_iff_capAllPL T X ws outP P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) (k + 1) nodes).mpr ⟨?_,
        (liveAllL_iff_capAllPL T X ws outP P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) k _).mp
        (ih _ (uInv_elimStepW P segs ent rd rankOf rr mE mR entLen e0 addr nodes hu)
          (memVarsIn_elimStepW segs e0 addr ent nodes hmv) hP.2
          (fun q hq => hsol q (by rw [elimFrameEqsV]; exact List.mem_append_right _ hq)))⟩
      have hs1 := solves_of_withLeaf (ν := ν) (v := elimLeaf T X ws segs e0 addr ent k nodes)
        (eqs := stepFrameEqs segs e0 addr ent nodes) (fun q hq => hsol q (by
          rw [elimFrameEqsV]; exact List.mem_append_left _ hq))
      have hL := capStepProgram_lifted T hτ pv P st X ws segs e0 addr ent ν
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes hmv hP.1 hs1
      refine capStepProgram_mono segs e0 addr (fun p' x h => ?_) nodes
        (capStepProgram_and segs e0 addr nodes (capStepProgram_ready P segs ent rd rankOf rr e0 addr nodes hu) hL)
      obtain ⟨hr, hPt, hm, -⟩ := h
      exact capLiveL_td T lo tl loT hτ pv D₀ untyped hcount P κ st X ws outP segs addr ent ν rd rankOf rr I hDL d hX
        hout hPL mE mR entLen hr hPt hm

end TDLive

end SymPlGH.Record.Direct
