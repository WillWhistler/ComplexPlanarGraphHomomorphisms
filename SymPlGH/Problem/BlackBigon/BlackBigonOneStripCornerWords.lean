module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCornerReplay
public import SymPlGH.Problem.Degree.DegreeTwoCornerStripPacket

/-!
# Certify the shared mate and every rewritten corner word

The word table keeps its old signed prefix. The mate is appended
once and the corner leaves are updated in the actual printed order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

attribute [local irreducible] cornerFanStripReplayProgram blackBigonOneStripCornerFanProgram
  blackBigonOneStripCornerReplayProgram

set_option maxRecDepth 2400 in
/-- Write the same addressed dual before all concatenations on
this measured list of live corners. -/
theorem cornerFanStripReplayProgram_dualTyped {n births cuts : ℕ} (d : WordDag ℕ n)
    (prior : WordDag.EditTrace ℕ d births cuts) (old fan : List ℕ) (source : Fin n) (oldFirst : List Bool)
    (fit : ∀ a ∈ old, a < n) (present : ∀ flag ∈ fan, flag < old.length) (distinct : fan.Nodup) :
    let dual := d.push (.dual source)
    let out := cornerFanStripReplayProgram.run ((dual.addressedWord,old),fan,n,oldFirst)
    ∃ extension : WordDag.Extension dual,
      out.1 = extension.dag.addressedWord ∧ extension.size = n+1+fan.length ∧ dual.addressedWord <+: out.1 ∧
      out.2.length = old.length ∧ (∀ flag, flag ∉ fan → out.2[flag]? = old[flag]?) ∧
      Nonempty (WordDag.EditTrace ℕ extension.dag (births+1+fan.length) cuts) ∧
      ∀ j : Fin fan.length, let flag := fan.get j
        ∃ (handle : Fin extension.size) (previous : Fin n),
          handle.val = n+1+j.val ∧ old[flag]? = some previous.val ∧ out.2[flag]? = some handle.val ∧
          extension.dag.node handle = if oldFirst[flag]?.getD false then
            .cat (previous.castLE ((Nat.le_succ n).trans extension.grows)) ((Fin.last n).castLE extension.grows)
          else .cat ((Fin.last n).castLE extension.grows)
              (previous.castLE ((Nat.le_succ n).trans extension.grows)) := by
  intro dual out
  have laterFit : ∀ a ∈ old, a < n+1 := fun a ha => (fit a ha).trans (Nat.lt_succ_self n)
  obtain ⟨extension,table,width,kept,aligned,unchanged,edit,written⟩ :=
    cornerFanStripReplayProgram_typed dual (prior.append (.dual source)) old fan (Fin.last n) oldFirst
      laterFit present distinct
  refine ⟨extension,table,width,kept,aligned,unchanged,edit,?_⟩
  intro j flag
  obtain ⟨handle,atOld,numbered,old_read,newRead,rule⟩ := written j
  let previous : Fin n := ⟨atOld.val,fit _ (List.mem_of_getElem? old_read)⟩
  have same : atOld.castLE extension.grows = previous.castLE ((Nat.le_succ n).trans extension.grows) :=
    Fin.ext rfl
  exact ⟨handle,previous,numbered,old_read,newRead,by simpa only [same] using rule⟩

end SymPlGH.Record
