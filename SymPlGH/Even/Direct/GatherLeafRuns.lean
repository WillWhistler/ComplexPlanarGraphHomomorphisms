module

public import SymPlGH.Even.Direct.Leaf.LeafRuns
public import SymPlGH.Even.Direct.UnglueLeaves
public import SymPlGH.Even.Direct.GatherFacts

/-!
# The steps of the gather carry the leaf-labelled replay

See Theorem 14.10 and Lemmas 14.11 and 14.23. The labelled words of a run of the gather are
prescribed on the names of the later steps
(`SweepFrom`): the words of the wires born there. The fusion of a disk writes no event and keeps every remaining
ribbon with its leaf-labelled word (`ReplayTable.FoldedExtraction.leafRun_fuseD`); the ungluing of a vacuum writes no
event and its born wire reads its own letter node, the word prescribed on it (`ReplayTable.leafRun_unglueD`); the exit
of the vacuum continues the born wire onto the new wire at its address (`ReplayTable.leafReplaysOn_exitVac`,
`ReplayTable.leafRun_exitD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The exit of a vacuum keeps the leaf-labelled replay** (Section 14) of labelled words that carry the
leaf-labelled word of the wire `r` on the new wire `r''`, which takes its address; the new strand ribbon carries a
strand letter, which is not old. -/
theorem leafReplaysOn_exitVac (m : Macro) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ)
    (wℓ : macroWord m ℓ = [(T.L.strand s,false)]) (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'')
    {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L) (hr'' : L r'' = m.leafWord r) :
    LeafReplaysOn T.oldLetters (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') L := by
  unfold exitVac
  refine rep.replaceRegion_of _ _ [] [(x, m.address ℓ), (r'', m.address r)] (by simpa using xr'')
    (fun e he hm => absurd hm (new e (by simpa using he))) (fun _ _ _ _ => rfl) (fun p hp hold => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have hw : m.1.word (m.address ℓ) = [(T.L.strand s, false)] := wℓ
    have hmem : (T.L.strand s, false) ∈ m.1.word (m.address ℓ) := by
      rw [hw]
      exact List.mem_singleton_self _
    exact absurd (hold _ hmem) (T.strand_notOld s)
  · exact hr''

/-- **The exit of a vacuum on the data carries the leaf-labelled replay** (Section 14): its event
continues the labelled word of the wire `r` onto the new wire, on which nothing is prescribed. -/
theorem leafRun_exitD (M : LiveMap) (D : ClearData) (i : ℕ) (pre : List StripLink) (y₁ y₂ ω r : ℕ)
    (wℓ : macroWord D.m (legName (M.name i)) = [(T.L.strand (M.shore i),false)])
    (rIn : r ∈ D.m.2.1.map Prod.fst) (oldR : ∀ a ∈ macroWord D.m r, a.1 ∈ T.oldLetters) (b kk : ℕ)
    (new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1], e ∉ D.m.2.1.map Prod.fst)
    (Bl : ℕ → LabelledWord) (unborn : Bl (sweepName b kk 1) = []) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) Bl D.m
      (T.exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1)).m
      (exitEvents r (macroWord D.m r).length (sweepName b kk 1)) := by
  intro L rep fresh
  have xr'' : sweepName b kk 0 ≠ sweepName b kk 1 := fun e => by
    have := (sweepName_injective b e).2; omega
  have rr'' : r ≠ sweepName b kk 1 := fun e => new (sweepName b kk 1) (by simp) (e ▸ rIn)
  have hLr : L r = D.m.leafWord r := rep r rIn oldR
  have hlen : (L r).length ≤ (macroWord D.m r).length := by
    rw [hLr, ← Macro.map_fst_leafWord, List.length_map]
  have h0 : L (sweepName b kk 1) = [] := by rw [fresh _ ⟨kk, 1, le_rfl, rfl⟩]; exact unborn
  obtain ⟨hout, hoff⟩ := replay_contEvents r (macroWord D.m r).length [sweepName b kk 1] L hlen
    (by simpa using rr'') (List.nodup_singleton _) (fun w hw => by rw [List.mem_singleton.mp hw]; exact h0)
  have hr'' : replayRecord L (exitEvents r (macroWord D.m r).length (sweepName b kk 1)) (sweepName b kk 1) = L r :=
    hout _ (by simp)
  have hoff' : ∀ x, x ≠ sweepName b kk 1 →
      replayRecord L (exitEvents r (macroWord D.m r).length (sweepName b kk 1)) x = L x :=
    fun x hx => hoff x (by simpa using hx)
  have rep' : LeafReplaysOn T.oldLetters D.m
      (replayRecord L (exitEvents r (macroWord D.m r).length (sweepName b kk 1))) := fun e he hold => by
    rw [hoff' e (fun h => new (sweepName b kk 1) (by simp) (h ▸ he))]
    exact rep e he hold
  refine ⟨T.leafReplaysOn_exitVac D.m (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre) y₁ y₂ ω r
    (sweepName b kk 0) (sweepName b kk 1) wℓ new xr'' rep' (by rw [hr'', hLr]), fun x hx => ?_⟩
  obtain ⟨k', j, hk, rfl⟩ := hx
  have hne : sweepName b k' j ≠ sweepName b kk 1 := fun h => by have := (sweepName_injective b h).1; omega
  rw [hoff' _ hne]
  exact fresh _ ⟨k', j, by omega, rfl⟩

/-- **The ungluing of a vacuum on the data carries the leaf-labelled replay** (Section 14): it
writes no event, and the word prescribed on its born wire is the letter of its letter node. -/
theorem leafRun_unglueD (D : ClearData) (h : NamesOK D.m) (v : MacroVertex) (rest : List MacroVertex) (vb J : Expr)
    (κ ω x y b kk j f : ℕ) (hr : sweepName b kk j ∉ D.m.2.1.map Prod.fst) (Bl : ℕ → LabelledWord)
    (born : Bl (sweepName b kk j) = unglueLeaf D.m y) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) Bl D.m
      (unglueD D v rest vb J κ ω x y (sweepName b kk j) f).m [] := fun L rep fresh =>
  ⟨leafReplaysOn_unglueWriteLast D.m h v vb J κ ω x y (sweepName b kk j) hr rep
      (by show L (sweepName b kk j) = _; rw [fresh _ ⟨kk, j, le_rfl, rfl⟩, born]),
    fun x hx => fresh x (sweepFrom_mono (Nat.le_succ kk) hx)⟩

namespace FoldedExtraction

variable {T} (X : T.FoldedExtraction)

/-- **The fusion of a disk on the data carries the leaf-labelled replay** (Section 14): it writes no event
and keeps every remaining ribbon with its leaf-labelled word. -/
theorem leafRun_fuseD (D : ClearData) (h : NamesOK D.m) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (A : ℕ → Prop) (Bl : ℕ → LabelledWord) :
    LeafRun T.oldLetters A A Bl D.m (X.fuseD D O rest IO Bd).m [] :=
  LeafRun.of_keep fun _ rep => (rep.extendWords h _).replaceRegion_nil _ _ _

end FoldedExtraction

end ReplayTable

end SymPlGH.Record.Direct
