module

public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14OpenUnmarkedGhostsDisk
public import SymPlGH.Paper.Section14RecordMoveWBClearRootSafe
public import SymPlGH.Paper.Section14RecordMoveWBTermVacClean

/-!
# The disk facts of the stripped cleaned cleared state (Theorem 14.10, `The diagram`)

`wbDiskFacts_strip_clean₃`: the facts of the cleaned cleared state that read the disk (`WBDiskFacts`) hold for the
cleaning `s.strip.clean₃` after a move. The roots of the stripped cleared state are safe, so its cleaning drops its
ghosts (`clean₃_eq_dropGhosts`), and the disk of the state with the ghosts dropped is `wbClean_disk`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The disk facts of the cleaned cleared state, for the cleaning `strip.clean₃`.** -/
theorem wbDiskFacts_strip_clean₃ {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (laws : KitLaws Kt letters decs) :
    WBDiskFacts Kt letters decs PM
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ Kt) := by
  intro Dt _ _ st ds c d hu hcl hp spot hoi h
  have hrs : ∀ v ∈ ((st.liftAt c).wbClear Kt d).strip.verts, v.tree.RootSafe := by
    intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    exact h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot) u hu'
  obtain ⟨⟨-, honly⟩, hn, hr, hnd, hl⟩ := wbClean_disk laws hu hp spot h
  beta_reduce
  rw [clean₃_eq_dropGhosts Kt hrs]
  refine ⟨honly, ?_, hr, hnd, ?_⟩
  · intro ds₀ hp₀ hd
    apply hn
    simpa [OState.OuterP, OuterListed, hp₀, facePieces] using hd
  · rw [hl]
    rfl

end SymPlGH.Paper.Section14Record
