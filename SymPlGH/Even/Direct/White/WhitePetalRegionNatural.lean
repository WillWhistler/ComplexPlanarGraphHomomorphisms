module

public import SymPlGH.Even.Direct.White.WhitePetalNaturalMaps
public import SymPlGH.Decision.Even.RegionValue
public import SymPlGH.Decision.Even.Open.DiskBend
public import SymPlGH.Even.Direct.RegionDissolve
public import SymPlGH.Even.Direct.CyclicRows
public import SymPlGH.Even.Direct.ReplacePlanar
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The naturality of a plane old region

Section 14 (body fusion: every piece is natural for both physical passages,
and so is every tensor and composite of them) and Theorem 42.1 (every region gives an allowed map from
the ordered contour word to the unit by planar composition). A region `O` of nodes of a drawing is closed by one node
on its boundary ports `B` (`closedRegion`); it is plane when the port rows of `O` and the row `B` are plane rows. When
every node of `O` is natural for the passage of the strand of the shore `s` on its ports of old letters, the value of
the region is a natural state of the contour word (`ReplayTable.regionValue_naturalState`): the natural states are
plane maps (`naturalPlaneMaps`), and the value of a plane region of plane maps is a plane map of its contour
(`SymPlGH.Decision.Even.regionValue_mem`). With two boundary ribbons, the output `u` (word `U`) and the input `w` (word
`W`), the contour state bent by `isNaturalMap_bendTail` is the naturality of the interior `O : W → U`, pointwise
in the colours of the other ribbons (`ReplayTable.regionValue_natural`: the form read by the white bigon and the folded
petal); with one boundary ribbon `u` the interior is a natural state (`ReplayTable.regionValue_natural_one`).

* `closedRegion`, `macroWord_closedRegion`, `closedRegion_wellFormed`, `closedRegion_portLabels`,
  `closedRegion_opposite`.
* `ribbonEnds`, `regionPorts_of_names`, `regionEnds_two`, `regionEnds_one`.
* `emptyRowsMap`, `rowsPlanar_empty`, `closeSteps_two`, `closeSteps_one`, `rowsPlanar_single`.
* `ReplayTable.magic_alphabet`, `nodeFun_eq_nodeState`.
* `ReplayTable.regionValue_naturalState`, `ReplayTable.regionValue_natural`, `ReplayTable.regionValue_natural_one`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open scoped BigOperators

section Ends

/-- The two ends of every listed ribbon. -/
def ribbonEnds (N : List ℕ) : List (ℕ × Bool) := N.map (·,false) ++ N.map (·,true)

/-- The ribbon ends of a list of names without repeats have no repeats. -/
theorem ribbonEnds_nodup {N : List ℕ} (nd : N.Nodup) : (ribbonEnds N).Nodup := by
  unfold ribbonEnds
  refine List.nodup_append.mpr ⟨nd.map fun a b e => by simpa using e, nd.map fun a b e => by simpa using e, ?_⟩
  intro x hx y hy e
  simp only [List.mem_map] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  simp at e

/-- The ribbon ends are closed under flipping the end. -/
theorem ribbonEnds_mate {N : List ℕ} {r : ℕ} {b : Bool} (h : (r,b) ∈ ribbonEnds N) : (r,!b) ∈ ribbonEnds N := by
  unfold ribbonEnds at h ⊢
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
  rcases h with ⟨a,ha,rfl,rfl⟩ | ⟨a,ha,rfl,rfl⟩
  · exact Or.inr ⟨a,ha,rfl,rfl⟩
  · exact Or.inl ⟨a,ha,rfl,rfl⟩

/-- The names of the ribbon ends are the names twice. -/
theorem ribbonEnds_names (N : List ℕ) : (ribbonEnds N).map Prod.fst = N ++ N := by
  simp [ribbonEnds, List.map_map, Function.comp_def]

end Ends

section Closed

/-- Looking up a member in a list of names paired with images gives the image. -/
theorem lookup_map_pair (f : ℕ → ℕ) (e : ℕ) : ∀ names : List ℕ, e ∈ names →
    (names.map fun x => (x, f x)).lookup e = some (f e)
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      by_cases ex : e = x
      · subst ex
        simp
      · have hx : e ∈ xs := (List.mem_cons.mp h).resolve_left ex
        have hb : (e == x) = false := by simpa using ex
        simp only [List.map_cons, List.lookup, hb]
        exact lookup_map_pair f e xs hx

/-- A key paired with its looked up value is a member of the list. -/
theorem lookup_getD_mem {l : List (ℕ × ℕ)} {e : ℕ} (he : e ∈ l.map Prod.fst) : (e, (l.lookup e).getD 0) ∈ l := by
  induction l with
  | nil => simp at he
  | cons p l ih =>
      obtain ⟨k,a⟩ := p
      by_cases ek : e = k
      · subst ek
        simp [List.lookup]
      · have he' : e ∈ l.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons] at he
          exact he.resolve_left ek
        have hb : (e == k) = false := by simpa using ek
        simp only [List.lookup, hb]
        exact List.mem_cons_of_mem _ (ih he')

/-- **The drawing of a region closed by one node on its boundary** (Theorem 42.1): the word
program of `m`, the ribbons `names` at their addresses in `m`, the nodes `O` and one node reading the ports `B`. -/
def closedRegion (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ) : Macro :=
  (m.1, (names.map fun e => (e, (m.2.1.lookup e).getD 0), O ++ [((Sum.inl 0 : ℕ ⊕ Expr), B)]))

/-- The words of the closed region at its names are the words of the drawing. -/
theorem macroWord_closedRegion (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ) {e : ℕ}
    (he : e ∈ names) : macroWord (closedRegion m O B names) e = macroWord m e := by
  simp only [macroWord, closedRegion, lookup_map_pair _ e names he, Option.getD_some]

/-- The ports of the closed region are the ports of the nodes followed by the boundary. -/
theorem closedRegion_ports (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ) :
    (closedRegion m O B names).2.2.flatMap Prod.snd = O.flatMap Prod.snd ++ B := by
  simp [closedRegion, List.flatMap_append]

/-- The ribbon names of the closed region are the given names. -/
theorem closedRegion_ribbonNames (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ) :
    (closedRegion m O B names).ribbonNames = names := by
  simp [closedRegion, Macro.ribbonNames, List.map_map, Function.comp_def]

/-- **The closed region is a well-formed drawing**: its ribbons are distinct, every port is on a ribbon, every ribbon
has two ports, and its addresses and recipes are those of `m`. -/
theorem closedRegion_wellFormed (m : Macro) (wf : m.WellFormed) (O : List MacroVertex) (sub : O.Subperm m.2.2)
    (B : List (ℕ × Bool)) (names : List ℕ) (nd : names.Nodup)
    (pnames : ((O.flatMap Prod.snd ++ B).map Prod.fst).Perm (names ++ names))
    (namesIn : ∀ e ∈ names, e ∈ m.ribbonNames) :
    (closedRegion m O B names).WellFormed := by
  have rib := closedRegion_ribbonNames m O B names
  have portNames : ((closedRegion m O B names).2.2.flatMap fun v => v.2.map Prod.fst) =
      (O.flatMap Prod.snd ++ B).map Prod.fst := by
    rw [← closedRegion_ports m O B names, List.map_flatMap]
  refine ⟨by rw [rib]; exact nd, ?_, ?_, ?_, ?_⟩
  · intro v hv port hport
    rw [rib]
    have hp : port ∈ (closedRegion m O B names).2.2.flatMap Prod.snd := List.mem_flatMap.mpr ⟨v,hv,hport⟩
    rw [closedRegion_ports] at hp
    have := pnames.subset (List.mem_map_of_mem (f := Prod.fst) hp)
    rcases List.mem_append.mp this with h | h <;> exact h
  · intro e he
    rw [rib] at he
    rw [portNames, List.Perm.count_eq pnames, List.count_append, List.count_eq_one_of_mem nd he]
  · intro r hr
    simp only [closedRegion, List.mem_map] at hr
    obtain ⟨e,he,rfl⟩ := hr
    exact wf.addresses _ (lookup_getD_mem (namesIn e he))
  · intro v hv recipe hr
    simp only [closedRegion, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact wf.recipes v (sub.subset hv) recipe hr
    · simp at hr

/-- The ports of the closed region label its rows. -/
theorem closedRegion_portLabels (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ)
    (pnd : (O.flatMap Prod.snd ++ B).Nodup)
    (pmate : ∀ r b, (r,b) ∈ O.flatMap Prod.snd ++ B → (r,!b) ∈ O.flatMap Prod.snd ++ B) :
    (closedRegion m O B names).PortLabels (O.map Prod.snd ++ [B]) := by
  have flat : (O.map Prod.snd ++ [B]).flatten = O.flatMap Prod.snd ++ B := by
    simp [List.flatten_append, List.flatMap]
  refine ⟨by simp [closedRegion, List.map_map, Function.comp_def], by rw [flat]; exact pnd, fun r b h => ?_⟩
  rw [flat] at h ⊢
  exact pmate r b h

/-- **The two ends of every ribbon of the closed region carry opposite flags.** -/
theorem closedRegion_opposite (m : Macro) (O : List MacroVertex) (B : List (ℕ × Bool)) (names : List ℕ)
    (wf₀ : (closedRegion m O B names).WellFormed)
    (pl : (closedRegion m O B names).PortLabels (O.map Prod.snd ++ [B])) (pnd : (O.flatMap Prod.snd ++ B).Nodup) :
    ∀ a, ((closedRegion m O B names).dartPort ((closedRegion m O B names).toMap.pairing a)).2 =
      !((closedRegion m O B names).dartPort a).2 := by
  set m₀ := closedRegion m O B names with hm₀
  have portsNodup : m₀.portList.Nodup := by
    have : m₀.portList = O.flatMap Prod.snd ++ B := closedRegion_ports m O B names
    rw [this]
    exact pnd
  have port_eq : ∀ d : Fin m₀.toMap.dartCount, m₀.dartPort d = m₀.portList[d.val]'(by
      rw [m₀.length_portList]; exact d.isLt) := by
    intro d
    unfold Macro.dartPort
    rw [List.getD_eq_getElem]
  have inj : Function.Injective m₀.dartPort := by
    intro a b hab
    rw [port_eq, port_eq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff portsNodup).mp hab)
  intro a
  have same := (m₀.network_labels wf₀).paired a
  have ne : m₀.toMap.pairing a ≠ a := (m₀.toMap_wellFormed pl).2.2 a
  have pne : m₀.dartPort (m₀.toMap.pairing a) ≠ m₀.dartPort a := fun h => ne (inj h)
  change (m₀.dartPort a).1 = (m₀.dartPort (m₀.toMap.pairing a)).1 at same
  generalize m₀.dartPort a = P at same pne ⊢
  generalize m₀.dartPort (m₀.toMap.pairing a) = P' at same pne ⊢
  obtain ⟨e,b⟩ := P
  obtain ⟨e',b'⟩ := P'
  simp only at same
  subst same
  cases b <;> cases b' <;> simp_all

end Closed

section Nodes

variable {K : Type} [Field K] (A : Alphabet K)

/-- A node read as a function of its ports is the state it denotes. -/
theorem nodeFun_eq_nodeState (ws : WordProgram) (word word' : ℕ → Word) (v : MacroVertex)
    (same : ∀ p ∈ v.2, word' p.1 = word p.1) :
    SymPlGH.Decision.Even.nodeFun A ws word' v = nodeState A ws word v := by
  have pw : v.2.flatMap (portWord word') = v.2.flatMap (portWord word) :=
    List.flatMap_congr fun p hp => by simp only [portWord, same p hp]
  funext l
  rcases v with ⟨lab | recipe, ports⟩
  · simp only at pw
    simp only [SymPlGH.Decision.Even.nodeFun, nodeState, pw]
  · rfl

/-- The letters of a port word lie in a set containing the letters of the word. -/
theorem portWord_letters {word : ℕ → Word} {letters : List ℕ} {p : ℕ × Bool}
    (h : ∀ a ∈ word p.1, a.1 ∈ letters) : ∀ a ∈ portWord word p, a.1 ∈ letters := by
  intro a ha
  unfold portWord at ha
  split_ifs at ha
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    exact h b hb
  · exact h a ha

end Nodes

section Region

/-- **The ports of a region from its ribbon names**: the names of the ports are the internal ribbons twice and the
boundary ribbons once, the internal ribbons have their two ends and the boundary ports are read. -/
theorem regionPorts_of_names {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (Oports : (portList O).Perm (IO ++ (IO ++ Bd.map Prod.fst)))
    (ioEnds : ∀ e ∈ IO, (e,false) ∈ O.flatMap Prod.snd ∧ (e,true) ∈ O.flatMap Prod.snd)
    (bd : ∀ p ∈ Bd, p ∈ O.flatMap Prod.snd) (nd : (Bd.map Prod.fst ++ IO).Nodup) :
    (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ Bd) := by
  have ndIO : IO.Nodup := List.Nodup.of_append_right nd
  have ndF : (IO.map (·,false) ++ IO.map (·,true) ++ Bd).Nodup := by
    refine List.nodup_append.mpr ⟨ribbonEnds_nodup ndIO, List.Nodup.of_map Prod.fst (List.Nodup.of_append_left nd),
      fun x hx y hy e => ?_⟩
    subst e
    have hxIO : x.1 ∈ IO := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> exact ha
    exact List.disjoint_of_nodup_append nd (List.mem_map_of_mem hy) hxIO
  have sub : (IO.map (·,false) ++ IO.map (·,true) ++ Bd).Subperm (O.flatMap Prod.snd) := by
    refine ndF.subperm fun x hx => ?_
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | hx
    · exact (ioEnds a ha).1
    · exact (ioEnds a ha).2
    · exact bd x hx
  have len : (O.flatMap Prod.snd).length = (IO.map (·,false) ++ IO.map (·,true) ++ Bd).length := by
    have e1 : (O.flatMap Prod.snd).length = (portList O).length := by
      simp [portList]
    rw [e1, Oports.length_eq]
    simp
  exact (sub.perm_of_length_le (le_of_eq len)).symm

/-- The ports of a region with the output `u`, the input `w` and the internal ribbons `IO`, closed by the row
`[(w,false),(u,true)]`, are the two ends of its ribbons. -/
theorem regionEnds_two {O : List MacroVertex} {IO : List ℕ} {u w : ℕ}
    (ports : (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)])) :
    (O.flatMap Prod.snd ++ [(w,false),(u,true)]).Perm (ribbonEnds ([(w,false),(u,true)].map Prod.fst ++ IO)) := by
  refine (ports.append_right _).trans ?_
  rw [List.perm_iff_count]
  intro x
  simp only [ribbonEnds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.count_append,
    List.count_cons, List.count_nil, List.append_assoc]
  omega

/-- The letters of a dual word lie in a set containing the letters of the word. -/
theorem dualWord_letters {W : Word} {letters : List ℕ} (h : ∀ a ∈ W, a.1 ∈ letters) :
    ∀ a ∈ WordNode.dualWord W, a.1 ∈ letters := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact h b hb

end Region

section Plane

/-- The map with no darts. -/
def emptyRowsMap : MapCode where
  dartCount := 0
  rotation := id
  pairing := id

/-- The map of empty rows is plane. -/
theorem emptyRowsMap_isPlanar : emptyRowsMap.IsPlanar := by
  decide

/-- One empty row is the row of the map with no darts, a plane map. -/
theorem rowsPlanar_empty : RowsPlanar flipEnd' [([] : List (ℕ × Bool))] :=
  ⟨emptyRowsMap, Fin.elim0, [[]], emptyRowsMap_isPlanar, fun a => Fin.elim0 a, fun d => Fin.elim0 d,
    ⟨by simp, fun d => Fin.elim0 d, fun row hrow d hd => by
      simp only [List.mem_singleton] at hrow
      subst hrow
      simp at hd⟩, rfl⟩

/-- The two boundary rows of a disk on `u, w` and of its closing node reduce to one empty row. -/
theorem closeSteps_two (u w : ℕ) :
    LabelSteps flipEnd' [[(u,false),(w,true)],[(w,false),(u,true)]] [[]] := by
  refine LabelSteps.rotate_second (row' := [(u,true),(w,false)]) ⟨1,rfl⟩ ?_
  refine LabelSteps.contract (u,false) [(w,true)] [(w,false)] [] [[]] ?_
  exact LabelSteps.loop (w,true) [] [] [[]] (LabelSteps.refl _)

end Plane

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The passages are magic arrays for the dimensions of the coupon table. -/
theorem magic_alphabet (s : Bool) : MagicBlocks T.alphabet.dim T.oldLetters T.q (T.pass s) where
  idempotent x hx := by rw [T.dim_old hx]; exact (T.magic s).idempotent x hx
  selfAdjoint x hx := (T.magic s).selfAdjoint x hx
  orthogonal x hx := by rw [T.dim_old hx]; exact (T.magic s).orthogonal x hx
  rowOrthogonal x hx := by rw [T.dim_old hx]; exact (T.magic s).rowOrthogonal x hx
  column x hx := by rw [T.dim_old hx]; exact (T.magic s).column x hx
  row x hx := by rw [T.dim_old hx]; exact (T.magic s).row x hx

/-- A state of old letters natural for the dimensions of the table is natural for those of the old table. -/
theorem isNaturalState_old_dim {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {h : Blocks K} {t : List ℕ → K}
    (nat : IsNaturalState T.alphabet.dim T.q h W t) : IsNaturalState T.old.dim T.q h W t := by
  intro i j hi hj y' vy'
  rw [← T.sumOver_old_dim W old]
  exact nat i j hi hj y' (T.valid_alphabet_of_old old vy')

/-- **The value of a plane region of natural nodes is a natural state of its contour** (Section 14
and Theorem 42.1): for
nodes `O` of a well-formed drawing whose ports with the boundary row `B` are the two ends of the ribbons
`B.map Prod.fst ++ IO` and form plane rows, each node natural for the passage of the strand of the shore `s` on its
ports of old letters, the value of `O` over its internal ribbons `IO` is a state, natural for the extended passage, of
the dual of the word of `B`, read at the reversed colours of `B`. -/
theorem regionValue_naturalState [CharZero K] (m : Macro) (wf : m.WellFormed) (s : Bool) (O : List MacroVertex)
    (sub : O.Subperm m.2.2) (IO : List ℕ) (B : List (ℕ × Bool)) (nd : (B.map Prod.fst ++ IO).Nodup)
    (ends : (O.flatMap Prod.snd ++ B).Perm (ribbonEnds (B.map Prod.fst ++ IO)))
    (plane : RowsPlanar flipEnd' (O.map Prod.snd ++ [B]))
    (nodes : ∀ v ∈ O, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m)))
      (nodeState T.alphabet m.1 (macroWord m) v))
    (oldPorts : ∀ v ∈ O, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∃ U, IsNaturalState T.alphabet.dim T.q (extendBlocks T.oldLetters (T.pass s))
        (WordNode.dualWord (portsWord (macroWord m) B)) U ∧
      ∀ c, ValidOn T.alphabet.dim (macroWord m) c B →
        regionValue T.alphabet m.1 (macroWord m) IO O c = U (portsColour c B).reverse := by
  set names := B.map Prod.fst ++ IO with hnames
  have pnd : (O.flatMap Prod.snd ++ B).Nodup := ends.nodup_iff.mpr (ribbonEnds_nodup nd)
  have pmate : ∀ r b, (r,b) ∈ O.flatMap Prod.snd ++ B → (r,!b) ∈ O.flatMap Prod.snd ++ B :=
    fun r b h => ends.symm.subset (ribbonEnds_mate (ends.subset h))
  have pnames : ((O.flatMap Prod.snd ++ B).map Prod.fst).Perm (names ++ names) := by
    rw [← ribbonEnds_names]
    exact ends.map Prod.fst
  -- the ports of `O` carry the names of the region
  have port_in : ∀ v ∈ O, ∀ p ∈ v.2, p.1 ∈ names := by
    intro v hv p hp
    have hp' : p ∈ O.flatMap Prod.snd ++ B := List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hp⟩)
    have := pnames.subset (List.mem_map_of_mem (f := Prod.fst) hp')
    rcases List.mem_append.mp this with h | h <;> exact h
  have bIn : ∀ p ∈ B, p.1 ∈ names := fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  -- every name is read by a node of `O`
  have namesO : ∀ e ∈ names, e ∈ (O.flatMap Prod.snd).map Prod.fst := by
    intro e he
    have two : ((O.flatMap Prod.snd ++ B).map Prod.fst).count e = 2 := by
      rw [List.Perm.count_eq pnames, List.count_append, List.count_eq_one_of_mem nd he]
    have one : (B.map Prod.fst).count e ≤ 1 :=
      List.nodup_iff_count_le_one.mp (List.Nodup.of_append_left nd) e
    rw [List.map_append, List.count_append] at two
    exact List.count_pos_iff.mp (by omega)
  have namesIn : ∀ e ∈ names, e ∈ m.ribbonNames := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (namesO e he)
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    exact wf.ports v (sub.subset hv) p hpv
  set m₀ := closedRegion m O B names with hm₀
  have wf₀ : m₀.WellFormed := closedRegion_wellFormed m wf O sub B names nd pnames namesIn
  have pl : m₀.PortLabels (O.map Prod.snd ++ [B]) := closedRegion_portLabels m O B names pnd pmate
  have planar₀ : m₀.toMap.IsPlanar := (m₀.isPlanar_iff_rowsPlanar pl).mpr plane
  have opp := closedRegion_opposite m O B names wf₀ pl pnd
  have words : ∀ e ∈ names, macroWord m₀ e = macroWord m e := fun e he => macroWord_closedRegion m O B names he
  set S := naturalPlaneMaps (T.magic_alphabet s) (T.mate s) with hS
  have nodes₀ : ∀ v ∈ O, S.mem (portsWord (macroWord m₀) v.2)
      (SymPlGH.Decision.Even.nodeFun T.alphabet m₀.1 (macroWord m₀) v) := by
    intro v hv
    have same : ∀ p ∈ v.2, macroWord m₀ p.1 = macroWord m p.1 := fun p hp => words p.1 (port_in v hv p hp)
    rw [nodeFun_eq_nodeState T.alphabet m₀.1 (macroWord m) (macroWord m₀) v same]
    have pw : portsWord (macroWord m₀) v.2 = v.2.flatMap (portWord (macroWord m)) :=
      List.flatMap_congr fun p hp => by simp only [portWord, same p hp]
    rw [pw, naturalPlaneMaps_mem]
    refine (isNaturalState_extend_iff fun a ha => ?_).mpr (nodes v hv)
    obtain ⟨p,hp,hap⟩ := List.mem_flatMap.mp ha
    exact portWord_letters (oldPorts v hv p hp) a hap
  have hI : m₀.ribbonNames.Perm (B.map Prod.fst ++ IO) := by
    rw [closedRegion_ribbonNames]
  obtain ⟨U,hU,hV⟩ := SymPlGH.Decision.Even.regionValue_mem T.alphabet S m₀ wf₀ planar₀ opp O
    ((Sum.inl 0 : ℕ ⊕ Expr), B) rfl IO hI nodes₀
  have pwB : portsWord (macroWord m₀) B = portsWord (macroWord m) B :=
    List.flatMap_congr fun p hp => by simp only [portWord, words p.1 (bIn p hp)]
  refine ⟨U, ?_, fun c vc => ?_⟩
  · rw [← pwB]
    exact hU
  · have vc₀ : ValidOn T.alphabet.dim (macroWord m₀) c B := fun p hp => by
      rw [words p.1 (bIn p hp)]
      exact vc p hp
    rw [← hV c vc₀]
    refine (regionValue_congr_word T.alphabet m.1 (macroWord m) (macroWord m₀) IO O (fun e he => ?_) c).symm
    rcases he with he | he
    · exact words e (List.mem_append_right _ he)
    · obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
      exact words p.1 (port_in v hv p hp)

/-- The word of a port of the old region has old letters. -/
theorem oldWord_of_port {m : Macro} {O : List MacroVertex}
    (oldPorts : ∀ v ∈ O, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) {p : ℕ × Bool}
    (hp : p ∈ O.flatMap Prod.snd) : ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := by
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
  exact oldPorts v hv p hpv

/-- **The naturality of a plane old region from its input to its output** (Section 14; the form of the interior of the
white bigon, Theorem 14.10, and of the folded petal, Lemma 14.11): for nodes `O` of a well-formed drawing reading the
output
ribbon `u` (word `U`) unflagged, the input ribbon `w` (word `W`) flagged and the two ends of their internal ribbons
`IO`, plane when closed by the row `[(w,false),(u,true)]`, each node natural for the passage of the strand of the
shore `s` on its ports of old letters, the value of `O` is a natural map `W → U`, pointwise in the colours of the
other ribbons. -/
theorem regionValue_natural [CharZero K] (m : Macro) (wf : m.WellFormed) (s : Bool) (O : List MacroVertex)
    (sub : O.Subperm m.2.2) (IO : List ℕ) (u w : ℕ) (U W : Word) (wu : macroWord m u = U) (ww : macroWord m w = W)
    (nd : (u :: w :: IO).Nodup)
    (ports : (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)]))
    (plane : RowsPlanar flipEnd' (O.map Prod.snd ++ [[(w,false),(u,true)]]))
    (nodes : ∀ v ∈ O, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m)))
      (nodeState T.alphabet m.1 (macroWord m) v))
    (oldPorts : ∀ v ∈ O, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) (c : ℕ → List ℕ) :
    IsNaturalMap T.old.dim T.q (T.pass s) W U (fun y x =>
      regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c u y) w x)) := by
  have uw : u ≠ w := fun e => by simp [e] at nd
  have nd' : ([(w,false),(u,true)].map Prod.fst ++ IO).Nodup := by
    have : ([(w,false),(u,true)].map Prod.fst ++ IO) = w :: u :: IO := rfl
    rw [this]
    exact (List.Perm.swap u w IO).nodup_iff.mpr nd
  obtain ⟨Ust,hU,hV⟩ := T.regionValue_naturalState m wf s O sub IO [(w,false),(u,true)] nd' (regionEnds_two ports) plane
    nodes oldPorts
  have oldU : ∀ a ∈ U, a.1 ∈ T.oldLetters := by
    rw [← wu]
    exact T.oldWord_of_port oldPorts (p := (u,false)) (ports.symm.subset (by simp))
  have oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters := by
    rw [← ww]
    exact T.oldWord_of_port oldPorts (p := (w,true)) (ports.symm.subset (by simp))
  have hword : WordNode.dualWord (portsWord (macroWord m) [(w,false),(u,true)]) = U ++ WordNode.dualWord W := by
    simp only [portsWord, List.flatMap_cons, List.flatMap_nil, portWord, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, wu, ww, SymPlGH.Decision.Even.dualWord_append', dualWord_dualWord]
  rw [hword] at hU
  have oldUW : ∀ a ∈ U ++ WordNode.dualWord W, a.1 ∈ T.oldLetters := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact oldU a ha
    · exact dualWord_letters oldW a ha
  have hU' : IsNaturalState T.old.dim T.q (T.pass s) (U ++ WordNode.dualWord W) Ust :=
    T.isNaturalState_old_dim oldUW ((isNaturalState_extend_iff oldUW).mp hU)
  have mates : ∀ x ∈ WordNode.dualWord W ++ W, ∀ j i a b, T.pass s (x.1,!x.2) j i a b = T.pass s x i j b a := by
    intro x hx j i a b
    refine T.mate s x ?_ j i a b
    rcases List.mem_append.mp hx with hx | hx
    · exact dualWord_letters oldW x hx
    · exact oldW x hx
  have bent := SymPlGH.Decision.Even.Open.isNaturalMap_bendTail (T.magic s) [] U W (dualWord_letters oldW) mates
    (fun y _ => Ust y) (isNaturalMap_ofState (f := fun y (_ : List ℕ) => Ust y) hU')
  simp only [List.nil_append, List.length_nil, List.drop_zero] at bent
  refine SymPlGH.Decision.Even.Open.isNaturalMap_congr bent fun y x vy vx => ?_
  have vc : ValidOn T.alphabet.dim (macroWord m) (Function.update (Function.update c u y) w x)
      [(w,false),(u,true)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Function.update_self, ww]
      exact T.valid_alphabet_of_old oldW vx
    · simp only [Function.update_of_ne uw, Function.update_self, wu]
      exact T.valid_alphabet_of_old oldU vy
  rw [hV _ vc]
  simp [portsColour, portColour, Function.update_of_ne uw]

end ReplayTable

end SymPlGH.Record.Direct
