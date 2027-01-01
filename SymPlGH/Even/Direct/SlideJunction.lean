module

public import SymPlGH.Even.Direct.White.WhiteBigonChordUnfold
public import SymPlGH.Even.Direct.Typed.TypedSteps

/-!
# A grouping junction after a visit of a wire

See Section 14. A visit of a wire is a strip on the leg of a fringe leaf
or on a stem, its two `Y` ribbons the sections of the wire before and after it. After every visit the strip writes its
outer `Y` ribbon into a fresh ribbon `yo`, and a grouping junction of one crossing, reading the empty word and the word
of the wire at its address, passes the word on to the outer section `y` (Lemma 14.23: a strip on a stem has its
old wire
between grouping junctions; Theorem 14.10: a fresh grouping junction goes after every visit). The
junction is the identity
on the colours of the word (`junction_after_strip`), so the value is kept; two consecutive visits of one wire then share
no ribbon.

* `Macro.junctionAfter`: the step.
* `ReplayTable.junctionAfter_spec`: value, well-formedness, nodes, the kept words and the word of `yo`;
  `ReplayTable.typedStep_junctionAfter`: the route typing is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A grouping junction after a strip** (for Lemma 14.13): the strip from `legIn` to `legOut` on the wire
`yIn → y` writes the fresh ribbon `yo` instead of `y`, and a grouping junction of one crossing at the address of `y`
passes the word on to `y`. -/
def Macro.junctionAfter (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) : Macro :=
  m.replaceRegion [stripNode label legIn yIn y legOut]
    [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]] [] [(yo,m.address y)]

/-- The crossing word of one unflipped crossing is the word of its ribbon. -/
theorem crossWord_single (word : ℕ → Word) (y : ℕ) : crossWord word [(y,false)] = word y := by
  simp [crossWord,portWord]

/-- The words of a drawing after a junction differ only at the fresh ribbon. -/
theorem Macro.junctionAfter_word (m : Macro) (label legIn yIn y legOut yo e₀ x : ℕ) (hx : x ≠ yo) :
    macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) x = macroWord m x :=
  macroWord_replaceRegion m _ _ [] _ x (by simp) (by simpa using hx)

/-- A ribbon of the drawing keeps its name and its word through a junction writing a fresh ribbon. -/
theorem Macro.junctionAfter_keep (m : Macro) (label legIn yIn y legOut yo e₀ x : ℕ) (hx : x ∈ m.2.1.map Prod.fst)
    (new : yo ∉ m.2.1.map Prod.fst) :
    x ∈ (m.junctionAfter label legIn yIn y legOut yo e₀).2.1.map Prod.fst ∧
      macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) x = macroWord m x :=
  Macro.keep_replaceRegion m _ _ [] _ x hx (by simp) (by
    simp only [List.map_cons,List.map_nil,List.mem_singleton]; intro h; exact new (h ▸ hx))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A grouping junction after a strip, on the drawing** (Section 14): the value is kept, the drawing stays well
formed, the strip is replaced by the strip writing `yo` and the junction, every ribbon keeps its name and its word, the
new names are those of the drawing and `yo`, and `yo` reads the word of `y`. -/
theorem junctionAfter_spec (m : Macro) (wf : m.WellFormed) (label legIn yIn y legOut yo e₀ : ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (stripNode label legIn yIn y legOut :: X))
    (new : yo ∉ m.2.1.map Prod.fst) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.junctionAfter label legIn yIn y legOut yo e₀) ∧
      (m.junctionAfter label legIn yIn y legOut yo e₀).WellFormed ∧
      (m.junctionAfter label legIn yIn y legOut yo e₀).2.2.Perm
        (X ++ [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]]) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ (m.junctionAfter label legIn yIn y legOut yo e₀).2.1.map Prod.fst ∧
        macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) e = macroWord m e) ∧
      (∀ e ∈ (m.junctionAfter label legIn yIn y legOut yo e₀).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e = yo) ∧
      macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) yo = macroWord m y := by
  set R := [stripNode label legIn yIn y legOut] with hR
  set R' := [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]] with hR'
  set fr := [(yo,m.address y)] with hfr
  have m'eq : m.junctionAfter label legIn yIn y legOut yo e₀ = m.replaceRegion R R' [] fr := rfl
  rw [m'eq]
  have sub : R.Subperm m.2.2 := (List.sublist_append_left R X).subperm.trans hn.symm.subperm
  have hv : stripNode label legIn yIn y legOut ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have port_in : ∀ x ∈ [legIn,yIn,legOut,y], x ∈ m.2.1.map Prod.fst := fun x hx => by
    have hx' : x ∈ (stripNode label legIn yIn y legOut).2.map Prod.fst := by simpa [stripNode] using hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf.ports _ hv p hp
  have yoOut : yo ∉ [legIn,yIn,legOut,y] := fun h => new (port_in yo h)
  have frNames : fr.map Prod.fst = [yo] := rfl
  have ndFr : (fr.map Prod.fst).Nodup := by rw [frNames]; exact List.nodup_singleton _
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∈ (m.replaceRegion R R' [] fr).2.1.map Prod.fst ∧
      macroWord (m.replaceRegion R R' [] fr) e = macroWord m e := fun e he =>
    Macro.keep_replaceRegion m R R' [] fr e he (by simp) (by
      rw [frNames]; intro h; rw [List.mem_singleton.mp h] at he; exact new he)
  have wyo : macroWord (m.replaceRegion R R' [] fr) yo = macroWord m y := by
    rw [macroWord_replaceRegion_fresh m R R' [] fr ndFr yo (m.address y) (by simp [hfr]) (fun h => absurd h new)]
    rfl
  have portsR : (portList R).Perm ([] ++ ([] ++ [legIn,yIn,legOut,y])) := by
    simp [hR,portList,stripNode]
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ [legIn,yIn,legOut,y])) := by
    rw [frNames,List.perm_iff_count]; intro x
    simp only [hR',portList,List.flatMap_cons,List.flatMap_nil,stripNode,bundleNode,List.map_cons,List.map_nil,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.singleton_append,List.append_nil,
      List.count_append,List.count_cons,List.count_nil]
    omega
  have ylt : m.address y < m.1.length := m.address_lt wf y (port_in y (by simp))
  have wf' := m.wellFormed_replaceRegion_ports wf R R' [] fr sub [legIn,yIn,legOut,y] portsR portsR' List.nodup_nil
    ndFr (by simp) (by rw [frNames]; intro x hx; rw [List.mem_singleton.mp hx]; exact yoOut)
    (fun e he h => absurd h (by rw [frNames,List.mem_singleton] at he; rw [he]; exact new))
    (fun r hr => by rw [hfr,List.mem_singleton] at hr; rw [hr]; exact ylt)
    (by simp [hR',stripNode,bundleNode,junctionRecipe,Expr.Within,helen,ylt])
  refine ⟨?_,wf',?_,keep,fun e he => ?_,wyo⟩
  · rw [← one_mul (macroDenote T.alphabet (m.replaceRegion R R' [] fr))]
    refine macroDenote_replaceRegion T.alphabet m R R' [] fr 1 sub wf.names (by simp) List.nodup_nil
      (fun e he h => absurd h (by rw [frNames,List.mem_singleton] at he; rw [he]; exact new)) ndFr
      (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
        by simp⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    rw [one_mul]
    have vy : Valid T.alphabet.dim (macroWord m y) (c y) :=
      valid y (List.mem_filter.mpr ⟨port_in y (by simp),by simp⟩)
    have ne : yo ≠ legIn ∧ yo ≠ yIn ∧ yo ≠ legOut ∧ yo ≠ y := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at yoOut
      exact yoOut
    have j := junction_after_strip T.alphabet m.1 (macroWord (m.replaceRegion R R' [] fr)) label legIn yIn yo y legOut
      e₀ (m.address y) (macroWord m y) empty rfl wyo (keep y (port_in y (by simp))).2 ne c vy
    refine (regionValue_congr_word T.alphabet m.1 (macroWord m) (macroWord (m.replaceRegion R R' [] fr)) [] R
      (fun e he => ?_) c).symm.trans j.symm
    rcases he with he | he
    · exact absurd he List.not_mem_nil
    · have he' : e ∈ [legIn,yIn,legOut,y] := by simpa [hR,portList,stripNode] using he
      exact (keep e (port_in e he')).2
  · exact Macro.replaceRegion_nodes m R R' [] fr X hn
  · rcases Macro.names_replaceRegion_sub m R R' [] fr e he with h | h
    · exact Or.inl h
    · rw [frNames,List.mem_singleton] at h; exact Or.inr h

/-- **A grouping junction after a strip is a typed step** (Lemma 14.34): the strip is a coupon of list `1`, the
junction is the cup of the word of the wire. -/
theorem typedStep_junctionAfter (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (legIn yIn y legOut yo e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (stripNode (T.strip s) legIn yIn y legOut :: X)) (new : yo ∉ m.2.1.map Prod.fst)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀) := by
  obtain ⟨-,-,-,keep,-,wyo⟩ := T.junctionAfter_spec m wf (T.strip s) legIn yIn y legOut yo e₀ X hn new empty helen
  have sub : [stripNode (T.strip s) legIn yIn y legOut].Subperm m.2.2 :=
    (List.sublist_append_left [stripNode (T.strip s) legIn yIn y legOut] X).subperm.trans hn.symm.subperm
  have hv : stripNode (T.strip s) legIn yIn y legOut ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have yIn' : y ∈ m.2.1.map Prod.fst := wf.ports _ hv (y,true) (by simp [stripNode])
  have ylt : m.address y < m.1.length := m.address_lt wf y yIn'
  refine typedStep_replaceRegion T R m wf _ _ [] [(yo,m.address y)] sub (fun e he => absurd he List.not_mem_nil)
    (fun e he h => absurd h (by simp only [List.map_cons,List.map_nil,List.mem_singleton] at he; rw [he]; exact new))
    fun v hv => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact P.strip _ s _ _ _ _
  · refine nodeTypedIn_bundle T R _ e₀ (m.address y) yo [(y,false)] empty helen ylt ?_ ?_
    · rw [crossWord_single]; exact ((keep y yIn').2).symm
    · rw [crossWord_single]; exact wyo.trans ((keep y yIn').2).symm

end ReplayTable

end SymPlGH.Record.Direct
