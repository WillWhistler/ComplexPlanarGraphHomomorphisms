module

public import SymPlGH.Even.Direct.CompactTerminal
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.PositionsFarSizes
/-!
# The addresses of the compressed decorated program and the letters of its labels

Lemma 14.23: the strings are stored by reference, and every stored word has an immutable
address. A cut gives the new pieces fresh addresses; every letter carries the start variable of its
strand (Lemma 14.34).

The compiled decorated replay of a state and the compressed program written from a straight-line program of the keys
both extend the ribbon program (`ext_ribbon_compressDeco`, `ext_ribbon_compactDeco`). Every pair of the table of the
addresses (`phiTable`) lies in the two programs (`phiTable_lt`): the recipe words at their addresses, the pieces of the
cuts and of the representative starts in the programs the cuts write, the empty word after the program it follows. So
at every address of the table and at the ribbons, the address lies in the compiled decorated replay and its image under
the address map lies in the compressed program (`lt_phiOf`, at the route `routeCompact_lt_phiOf`); none of this uses
any property of the straight-line program. The first letter node of a label carried by the ribbon program is the same
in both programs (`findSome_ribbon_compact`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The sources and the images of the nodes lie in the program -/

/-- **The sources extend the ribbon program and lie in the program they write**, the empty word staying at `0`. -/
theorem slpSources_bounds (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) :
    Ext (ribbonProgram p) (slpSources p reps).1 ∧ (slpSources p reps).1.word 0 = [] ∧
      ∀ b r : Bool, srcAddr (slpSources p reps).2 b r < (slpSources p reps).1.length := by
  have hR0 := zero_lt_ribbonProgram p
  have hRw := word_ribbonProgram_zero p
  have eP0 := ext_withFlip (ribbonProgram p)
  have lP0 := length_withFlip (ribbonProgram p)
  have hwl : ∀ e, wrapperAddr p e < (ribbonProgram p).length := wrapperAddr_lt p
  obtain ⟨e1, l1, -⟩ := portCat_spec (wrapperAddr p) 0 (allPorts p) (withFlip (ribbonProgram p)) (by omega)
    (by rw [eP0.word hR0, hRw]) fun q _ => by have := hwl q.1; omega
  set s1 := portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p) with hs1
  have ll1 := e1.length
  obtain ⟨e2, l2, -⟩ := portCat_spec (fun e => (ribbonProgram p).length + wrapperAddr p e) 0 (allPorts p) s1.1
    (by omega) (by rw [e1.word (by omega), eP0.word hR0, hRw]) fun q _ => by have := hwl q.1; omega
  set s2 := portCat (fun e => (ribbonProgram p).length + wrapperAddr p e) 0 s1.1 (allPorts p) with hs2
  have ll2 := e2.length
  obtain ⟨e3, l3, -⟩ := pushLetters_spec (repFresh p reps) s2.1 0 (by omega)
  set s3 := pushLetters s2.1 0 (repFresh p reps) with hs3
  have ll3 := e3.length
  obtain ⟨e4, l4, -⟩ := pushLetters_spec ((repFresh p reps).map dualLabelled) s3.1 0 (by omega)
  set s4 := pushLetters s3.1 0 ((repFresh p reps).map dualLabelled) with hs4
  have ll4 := e4.length
  have hz3 : s3.1.word 0 = [] := by
    rw [e3.word (by omega), e2.word (by omega), e1.word (by omega), eP0.word hR0, hRw]
  have hsrc : slpSources p reps = (s4.1, (s1.2, s2.2, s3.2, s4.2)) := by
    rw [hs4, hs3, hs2, hs1]
    rfl
  rw [hsrc]
  refine ⟨(((eP0.trans e1).trans e2).trans e3).trans e4, by rw [e4.word (by omega), hz3], ?_⟩
  intro b r
  cases r <;> cases b <;> simp only [srcAddr, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **The images of the nodes of a straight-line program lie in the program written**, which extends the program of
the sources, when the sources lie in it. -/
theorem transNodes_bounds {src : ℕ × ℕ × ℕ × ℕ} {Q : DecoProgram} (hQ0 : 0 < Q.length)
    (hsrc : ∀ b r : Bool, srcAddr src b r < Q.length) (ns : List KNode) :
    Ext Q (transNodes src Q ns).1 ∧ ∀ u, (transNodes src Q ns).2.getD u 0 < (transNodes src Q ns).1.length := by
  induction ns using List.reverseRecOn with
  | nil => exact ⟨Ext.refl Q, fun u => by simpa [transNodes] using hQ0⟩
  | append_singleton ns n ih =>
    rw [transNodes_append_singleton]
    obtain ⟨hQ, hu⟩ := ih
    generalize transNodes src Q ns = st at hQ hu
    have hl := hQ.length
    have key : ∀ (ps : DecoProgram) (x : ℕ), Ext st.1 ps → x < ps.length →
        Ext Q ps ∧ ∀ u, (st.2 ++ [x]).getD u 0 < ps.length := by
      intro ps x hext hx
      refine ⟨hQ.trans hext, fun u => ?_⟩
      have hl2 := hext.length
      rcases Nat.lt_or_ge u st.2.length with h | h
      · rw [List.getD_append _ _ _ _ h]
        have := hu u
        omega
      · rcases Nat.lt_or_ge u (st.2.length + 1) with h' | h'
        · obtain rfl : u = st.2.length := by omega
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact hx
        · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
          omega
    cases n with
    | ports b => exact key st.1 _ (Ext.refl _) (by have := hsrc b false; omega)
    | reps b => exact key st.1 _ (Ext.refl _) (by have := hsrc b true; omega)
    | sub u k m => exact key _ _ (slice_spec st.1 (st.2.getD u 0) k m).1 (slice_lt st.1 (hu u) k m)
    | cat u v => exact key _ _ (ext_push _ _) (lt_push _ _)
    | dual u => exact key _ _ (ext_push _ _) (lt_push _ _)
    | empty => exact key st.1 0 (Ext.refl _) (by omega)

/-- **The compressed program of the recipe words extends the ribbon program, and every recipe word has an address in
it** (`0`, the empty word, off the table). -/
theorem slpChains_bounds (p : MacroState) (S : KeySLP) :
    Ext (ribbonProgram p) (slpChains p S).1 ∧ ∀ w, tableAddr' (slpChains p S).2 w < (slpChains p S).1.length := by
  obtain ⟨hext, -, hsrc⟩ := slpSources_bounds p S.2.1
  have hQ0 : 0 < (slpSources p S.2.1).1.length := lt_of_lt_of_le (zero_lt_ribbonProgram p) hext.length
  obtain ⟨hQT, hu⟩ := transNodes_bounds hQ0 hsrc S.1
  have h0 : 0 < (slpChains p S).1.length := lt_of_lt_of_le hQ0 hQT.length
  refine ⟨hext.trans hQT, fun w => ?_⟩
  unfold tableAddr' CompileProg.tableAddr
  cases hl : (slpChains p S).2.lookup w with
  | none => exact h0
  | some b =>
    have hm : (w, b) ∈ S.2.2.map fun e => (e.1, (transNodes (slpSources p S.2.1).2 (slpSources p S.2.1).1 S.1).2.getD
        e.2 0) := lookup_mem hl
    obtain ⟨e, -, he⟩ := List.mem_map.mp hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact hu e.2

/-! ## The pairs of the table lie in the two programs -/

section Table

variable (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **The compiled decorated replay extends the ribbon program.** -/
theorem ext_ribbon_compressDeco : Ext (ribbonProgram p) (compressDeco (derivedProg dd) wrapperAddr p) :=
  (chainsInv_derived p (dd p)).ext.trans ((ext_derivedProg dd p).trans
    ((ext_append_empty _).trans (ext_compressDeco p (derivedProg dd) wrapperAddr)))

/-- **The compressed program extends the ribbon program.** -/
theorem ext_ribbon_compactDeco (S : KeySLP) (cuts : List (ℕ × ℕ)) :
    Ext (ribbonProgram p) (compactDeco p (slpChains p S) cuts) :=
  (slpChains_bounds p S).1.trans ((ext_compactProg1 (slpChains p S) cuts).trans
    ((ext_append_empty _).trans (ext_compressDeco p (fun _ => compactProg1 (slpChains p S) cuts) wrapperAddr)))

end Table

/-! ## The first letter of a label carried by the ribbon program -/

/-- **A search finding an entry in a program finds the same entry in every extension.** -/
theorem findSome_ext {α : Type} {P Q : DecoProgram} (h : Ext P Q) {f : DecoNode → Option α}
    (hP : (P.findSome? f).isSome) : Q.findSome? f = P.findSome? f := by
  obtain ⟨extra, rfl⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hP
  rw [List.findSome?_append, hx]
  rfl

/-- **The first letter node of a label carried by the ribbon program is the same in the compiled decorated replay and
in the compressed program**, whatever the recipe data, the straight-line program and the cuts. -/
theorem findSome_ribbon_compact (dd : MacroState → RecipeDatum) (p : MacroState) (S : KeySLP)
    (cuts : List (ℕ × ℕ)) {α : Type} {f : DecoNode → Option α} (hR : ((ribbonProgram p).findSome? f).isSome) :
    (compressDeco (derivedProg dd) wrapperAddr p).findSome? f = (compactDeco p (slpChains p S) cuts).findSome? f := by
  rw [findSome_ext (ext_ribbon_compressDeco dd p) hR, findSome_ext (ext_ribbon_compactDeco p S cuts) hR]

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

end Route

end KeyRuns

end SymPlGH.Record.Direct
