module

public import SymPlGH.Decision.Even.Open.StateMoveMarks
public import SymPlGH.Decision.Even.Open.OldNF
public import SymPlGH.Decision.Even.Open.StateVisitPlan

/-!
# The normal form of a root tree and the names of a pass, as definitions

The normal form of a root tree (`Pushes`) and the pass of a black corner (`OState.passNext`) take new names. Here the
normal form is a function of the tree and of a choice of names for each gap (`CTree.pushNF`), the corners of the
contour are chosen by `OState.rootBareCorners`, and the state with the root tree made bare is `OState.rootBareNext`.
Names that meet the freshness conditions of the library (`BlockFresh`, `PassNames`) are parameters of every lemma;
`freshBlock` and `OState.passNames` are one choice of them from a supply.

* `CTree.pushNF_spec`: with fresh names for the gaps, `pushNF` is a normal form with distinct names avoiding the
  given list and carrying the letters of its cups;
* `StateInv.rootBareNext_data`: the facts of `StateInv.exists_rootBare` for `OState.rootBareNext`;
* `StateInv.passNext_of_names`: the pass with names meeting `PassNames` has the data of a pass, the invariant and the
  value;
* `nfTerms`: one expansion of a generated state in the terms of the normal form (`NFExpansion`, `nfTerms_spec`);
* `OState.visitChoice`: one choice of the host, the fringe sides and the corner sides of a host visit (`VisitData`,
  `StateInv.visitChoice_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Choices from a property -/

/-- **A split of a list at a member**: the lists before and after one of its occurrences. -/
def listSplit {α : Type} (l : List α) (a : α) : List α × List α :=
  @Classical.epsilon _ ⟨([], [])⟩ fun p => l = p.1 ++ a :: p.2

theorem listSplit_spec {α : Type} {l : List α} {a : α} (h : a ∈ l) :
    l = (listSplit l a).1 ++ a :: (listSplit l a).2 := by
  obtain ⟨s, t, e⟩ := List.append_of_mem h
  exact Classical.epsilon_spec (p := fun p : List α × List α => l = p.1 ++ a :: p.2) ⟨(s, t), e⟩

/-! ### The normal form of a tree with given names -/

section NF

variable {ltr : ℕ → Letter}

/-- **Fresh names for the gaps** of a normal form: for each stack and each list `u` of names without repetition, the
names `blk ps u` carry, strip by strip, the word of the stack and its flips, are new after `u`, and avoid `avoid`. -/
def BlockFresh (ltr : ℕ → Letter) (avoid : List ℕ) (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) : Prop :=
  ∀ ps u, u.Nodup →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps (blk ps u) ∧
    (u ++ gapLegs (blk ps u)).Nodup ∧ ∀ n ∈ avoid, n ∉ gapLegs (blk ps u)

/-- **One choice of fresh names for the gaps**, from a supply (`freshBlock_spec`). -/
def freshBlock (ltr : ℕ → Letter) (avoid : List ℕ) (ps : StripStack) (u : List ℕ) : List (List ℕ × List ℕ) :=
  Classical.epsilon fun block : List (List ℕ × List ℕ) => u.Nodup →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block ∧
    (u ++ gapLegs block).Nodup ∧ ∀ n ∈ avoid, n ∉ gapLegs block

theorem freshBlock_spec (hf : Supply ltr) (avoid : List ℕ) : BlockFresh ltr avoid (freshBlock ltr avoid) := by
  intro ps u hu
  have hex : ∃ block : List (List ℕ × List ℕ), u.Nodup →
      List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block ∧
      (u ++ gapLegs block).Nodup ∧ ∀ n ∈ avoid, n ∉ gapLegs block := by
    obtain ⟨block, h⟩ := exists_block hf avoid ps u hu
    exact ⟨block, fun _ => h⟩
  exact Classical.epsilon_spec hex hu

mutual
/-- **The normal form of a tree below a stack** with the names `blk` at its gaps: the chains and the cups of
`Pushes` (every strip moved outward through every COPY vertex below it; at the gap between two children the names
`blk ps u` split the stack and give the cup block `cupBlock`). -/
def CTree.pushNF (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    CTree → StripStack → List ℕ → List CTree × List (Word × List ℕ × List ℕ)
  | .leaf k, ps, _ => ([stackOn ps (.leaf k)], [])
  | .decoder d a, ps, _ => ([stackOn ps (.decoder d a)], [])
  | .strip S a b c, ps, u => CTree.pushNF blk c (ps ++ [(S, a, b)]) u
  | .copy cs, ps, u => CForest.pushNF blk cs ps u

/-- The normal form of a COPY vertex below a stack, with the names `blk` at its gaps. -/
def CForest.pushNF (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    CForest → StripStack → List ℕ → List CTree × List (Word × List ℕ × List ℕ)
  | .nil, ps, _ => ([stackOn ps (.copy .nil)], [])
  | .cons c .nil, ps, u => CTree.pushNF blk c ps u
  | .cons c (.cons c' cs), ps, u =>
      let block := blk ps u
      let A := CTree.pushNF blk c (stackLeft ps block) (u ++ gapLegs block)
      let B := CForest.pushNF blk (.cons c' cs) (stackRight ps block) (u ++ gapLegs block ++ cupLegs A.2)
      (A.1 ++ B.1, A.2 ++ cupBlock ps block :: B.2)
end

/-- The normal form of a COPY vertex with at least two children, unfolded. -/
theorem CForest.pushNF_cons_cons (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) (c c' : CTree) (cs : CForest)
    (ps : StripStack) (u : List ℕ) :
    CForest.pushNF blk (.cons c (.cons c' cs)) ps u =
      ((CTree.pushNF blk c (stackLeft ps (blk ps u)) (u ++ gapLegs (blk ps u))).1 ++
        (CForest.pushNF blk (.cons c' cs) (stackRight ps (blk ps u))
          (u ++ gapLegs (blk ps u) ++ cupLegs (CTree.pushNF blk c (stackLeft ps (blk ps u))
            (u ++ gapLegs (blk ps u))).2)).1,
      (CTree.pushNF blk c (stackLeft ps (blk ps u)) (u ++ gapLegs (blk ps u))).2 ++
        cupBlock ps (blk ps u) :: (CForest.pushNF blk (.cons c' cs) (stackRight ps (blk ps u))
          (u ++ gapLegs (blk ps u) ++ cupLegs (CTree.pushNF blk c (stackLeft ps (blk ps u))
            (u ++ gapLegs (blk ps u))).2)).2) := by
  rw [CForest.pushNF]

mutual
/-- **The normal form with fresh names** (`exists_pushes` with the names given): with fresh names at the gaps,
`pushNF` is a normal form whose cup names are distinct, new after `u`, avoid `avoid`, and carry the letters of the
cups. -/
theorem CTree.pushNF_spec {avoid : List ℕ} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hb : BlockFresh ltr avoid blk) : ∀ (t : CTree) (ps : StripStack) (u : List ℕ), u.Nodup →
      Pushes ps t (t.pushNF blk ps u).1 (t.pushNF blk ps u).2 ∧ (u ++ cupLegs (t.pushNF blk ps u).2).Nodup ∧
      (∀ n ∈ avoid, n ∉ cupLegs (t.pushNF blk ps u).2) ∧ CupsLetters ltr (t.pushNF blk ps u).2
  | .leaf k, ps, u, hu => ⟨.leaf ps k, by simpa [CTree.pushNF, cupLegs] using hu, by simp [CTree.pushNF, cupLegs],
      by simp [CTree.pushNF, CupsLetters]⟩
  | .decoder d a, ps, u, hu => ⟨.decoder ps d a, by simpa [CTree.pushNF, cupLegs] using hu,
      by simp [CTree.pushNF, cupLegs], by simp [CTree.pushNF, CupsLetters]⟩
  | .strip S a b c, ps, u, hu => by
      obtain ⟨h, hnd, ha, hl⟩ := CTree.pushNF_spec hb c (ps ++ [(S, a, b)]) u hu
      exact ⟨.strip ps S a b c _ _ h, hnd, ha, hl⟩
  | .copy cs, ps, u, hu => CForest.pushNF_spec hb cs ps u hu

theorem CForest.pushNF_spec {avoid : List ℕ} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hb : BlockFresh ltr avoid blk) : ∀ (cs : CForest) (ps : StripStack) (u : List ℕ), u.Nodup →
      Pushes ps (.copy cs) (cs.pushNF blk ps u).1 (cs.pushNF blk ps u).2 ∧
      (u ++ cupLegs (cs.pushNF blk ps u).2).Nodup ∧ (∀ n ∈ avoid, n ∉ cupLegs (cs.pushNF blk ps u).2) ∧
      CupsLetters ltr (cs.pushNF blk ps u).2
  | .nil, ps, u, hu => ⟨.nil ps, by simpa [CForest.pushNF, cupLegs] using hu, by simp [CForest.pushNF, cupLegs],
      by simp [CForest.pushNF, CupsLetters]⟩
  | .cons c .nil, ps, u, hu => by
      obtain ⟨h, hnd, ha, hl⟩ := CTree.pushNF_spec hb c ps u hu
      exact ⟨.one ps c _ _ h, hnd, ha, hl⟩
  | .cons c (.cons c' cs), ps, u, hu => by
      obtain ⟨hb₀, hbnd, hba⟩ := hb ps u hu
      obtain ⟨h₁, hnd₁, ha₁, hl₁⟩ := CTree.pushNF_spec hb c (stackLeft ps (blk ps u)) (u ++ gapLegs (blk ps u)) hbnd
      obtain ⟨h₂, hnd₂, ha₂, hl₂⟩ := CForest.pushNF_spec hb (.cons c' cs) (stackRight ps (blk ps u))
        (u ++ gapLegs (blk ps u) ++ cupLegs (CTree.pushNF blk c (stackLeft ps (blk ps u))
          (u ++ gapLegs (blk ps u))).2) hnd₁
      have hlen : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
          gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps (blk ps u) :=
        hb₀.imp fun {x gp} h => ⟨by rw [← h.1, List.length_map], by rw [← List.length_map (f := flipLetter),
          ← h.2, List.length_map]⟩
      have hperm := perm_gapLegs_cupBlock ps (blk ps u)
      rw [CForest.pushNF_cons_cons]
      refine ⟨.cons ps c c' cs (blk ps u) _ _ _ _ hlen h₁ h₂, ?_, ?_, ?_⟩
      · rw [cupLegs_append_cons]
        refine (List.Perm.nodup_iff ?_).mp hnd₂
        rw [List.perm_iff_count]
        intro n
        have := hperm.count_eq n
        simp only [List.count_append] at this ⊢
        omega
      · intro n hn h
        rw [cupLegs_append_cons, List.mem_append, List.mem_append] at h
        rcases h with h | h | h
        · exact ha₁ n hn h
        · exact hba n hn (hperm.mem_iff.mpr h)
        · exact ha₂ n hn h
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hl₁ x h
        rcases List.mem_cons.mp h with rfl | h
        · exact cupBlock_letters hb₀
        · exact hl₂ x h
end

end NF

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The root tree of a vertex made bare, as a definition -/

namespace OState

/-- **The names a normal form of a root tree avoids**: the legs of the state and the legs of every fringe. -/
def rootBareAvoid (st : OState D) : List ℕ :=
  st.legs ++ (Finset.univ : Finset D).toList.flatMap fun e => intervalLegs (st.fringes e)

/-- **The corners of the new contour** of a vertex `ds` whose tree has become `T'` with the cups `cups`
(`CupsIn.distrib_darts`): the items of each white corner and the cups it holds. -/
def rootBareCorners (st : OState D) (ds : List D) (T' : CTree) (cups : List (List ℕ × List ℕ)) :
    (D → List Item) × (D → List (List ℕ × List ℕ)) :=
  @Classical.epsilon _ ⟨(fun _ => [], fun _ => [])⟩ fun p =>
    T'.items = (ds.map p.1).flatten ∧ cups = (ds.map p.2).flatten ∧
      (∀ x ∈ ds, CupsIn (st.cornerItems x) (p.1 x) (p.2 x)) ∧
      ∀ x, (x ∉ ds ∨ st.black x = true) → p.1 x = st.cornerItems x ∧ p.2 x = []

/-- **The state with the root tree `T` of the vertex `⟨r, ds, T⟩` made bare**, with the names `blk` at the gaps:
the tree becomes one COPY vertex over the chains of `T.pushNF blk [] []`, the cups go into the white corners of the
vertex (`rootBareCorners`), the other records are `pre` and `post` (`OState.vertCups`). -/
def rootBareNext (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (T : CTree)
    (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) : OState D :=
  st.vertCups pre post r ds (.copy (CForest.ofList (T.pushNF blk [] []).1))
    (st.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1
    (cupPairs (T.pushNF blk [] []).2)

end OState

section RootBare

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {r : D} {ds : List D}
  {T : CTree}

include inv in
/-- **The facts of the root tree made bare** (`StateInv.exists_rootBare` for the definitions): with fresh names at
the gaps, the chains and cups of `T.pushNF blk [] []` are a normal form of `T` with the letters of its cups, the
corners of `rootBareCorners` give the data of `OState.vertCups`, and the cups avoid the legs of every fringe. -/
theorem StateInv.rootBareNext_data {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hb : BlockFresh st.ltr st.rootBareAvoid blk) (hv : st.verts = pre ++ ⟨r, ds, T⟩ :: post) :
    Pushes [] T (T.pushNF blk [] []).1 (T.pushNF blk [] []).2 ∧ CupsLetters st.ltr (T.pushNF blk [] []).2 ∧
      VertCupsData Kt letters decs st pre post r ds T (.copy (CForest.ofList (T.pushNF blk [] []).1))
        (st.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1
        (st.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).2
        (cupPairs (T.pushNF blk [] []).2) ∧
      ∀ e, ∀ n ∈ intervalLegs (st.fringes e), n ∉ cupLegs (T.pushNF blk [] []).2 := by
  have hmem : (⟨r, ds, T⟩ : VRec D) ∈ st.verts := by
    rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hp, hnd, havoid, hl⟩ := CTree.pushNF_spec hb T [] [] List.nodup_nil
  set chains := (T.pushNF blk [] []).1 with hchains
  set cups := (T.pushNF blk [] []).2 with hcupsdef
  obtain ⟨M, hM, hcups⟩ := hp.contour
  have hM' : (CTree.copy (CForest.ofList chains)).items = M := by
    simpa [CTree.items, CForest.items_ofList, stackA, stackB] using hM
  have hT : T.items = (ds.map st.cornerItems).flatten := inv.items _ hmem
  rw [hT] at hcups
  have hds : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup hmem)).2
  obtain ⟨ci', cx, hn, hc, hin, hoff⟩ := CupsIn.distrib_darts (black := st.black) (ci := st.cornerItems)
    (cn := st.cname) (fun x hx => by simp [OState.cornerItems, hx]) ds hds (inv.alt_darts hmem) hcups
  have hcor := Classical.epsilon_spec (p := fun p : (D → List Item) × (D → List (List ℕ × List ℕ)) =>
    (CTree.copy (CForest.ofList chains)).items = (ds.map p.1).flatten ∧ cupPairs cups = (ds.map p.2).flatten ∧
      (∀ x ∈ ds, CupsIn (st.cornerItems x) (p.1 x) (p.2 x)) ∧
      ∀ x, (x ∉ ds ∨ st.black x = true) → p.1 x = st.cornerItems x ∧ p.2 x = [])
    ⟨(ci', cx), hM'.trans hn, hc, hin, hoff⟩
  obtain ⟨hn', hc', hin', hoff'⟩ := hcor
  obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok _ hmem
  have hwf' : T.WF (Kt.strand (st.C.shore r)) letters := hwf
  have hread : T.NodesRead (Kt.strand (st.C.shore r)) st.ltr := (CTree.nodesRead_iff st.ltr T hwf').mp hword.symm
  have hch := hp.chains_ok st.ltr hl (fun x hx => by simp at hx) (fun x hx => by simp at hx) hwf' hread hdecs
  have hwfT : (CTree.copy (CForest.ofList chains)).WF (Kt.strand (st.C.shore r)) letters :=
    (CForest.WF_ofList _ chains).mpr fun c hc => (hch c hc).1
  refine ⟨hp, hl, ⟨hv, hn', hc', hin', hoff', ?_, ?_, ?_, ⟨hwfT, ?_, ?_⟩⟩, ?_⟩
  · intro p hp'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
    exact ⟨x.1, (hl x hx).1, (hl x hx).2⟩
  · rw [cupNames_cupPairs]
    simpa using hnd
  · intro n hn h
    rw [cupNames_cupPairs] at h
    exact havoid n (List.mem_append_left _ hn) h
  · exact ((CTree.nodesRead_iff st.ltr _ hwfT).mpr
      ((CForest.nodesRead_ofList st.ltr chains).mpr fun c hc => (hch c hc).2.1)).symm
  · exact (CForest.decsIn_ofList _ chains).mpr fun c hc => (hch c hc).2.2
  · intro e n hn h
    exact havoid n (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hn⟩)) h

include inv in
/-- **The root tree made bare keeps the invariant, the value, the marks and the tree pieces**, with fresh names at
the gaps. -/
theorem StateInv.rootBareNext_marks (laws : KitLaws Kt letters decs) {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hb : BlockFresh st.ltr st.rootBareAvoid blk) (hv : st.verts = pre ++ ⟨r, ds, T⟩ :: post) (hm : st.MarksOnce)
    (hrf : st.RootsFirst) :
    StateInv Kt letters decs PM (st.rootBareNext pre post r ds T blk) ∧
      (∀ m₁ m₂, (st.rootBareNext pre post r ds T blk).value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      (st.rootBareNext pre post r ds T blk).MarksOnce ∧ (st.rootBareNext pre post r ds T blk).RootsFirst := by
  obtain ⟨hp, hl, dat, hfr⟩ := inv.rootBareNext_data hb hv
  exact ⟨inv.vertCups dat, fun m₁ m₂ => ((dat.treeStep inv laws hp hl hfr).value_eq m₁ m₂).symm,
    OState.MarksOnce.vertCups inv dat hm, OState.RootsFirst.vertCups hrf pre post r ds _ _ _⟩

end RootBare

/-! ### The names of a pass, as parameters -/

/-- **Names for the pass of the black corner `r`**: `yf` carries the word of the interval of the fringes of `left r`,
`ys` its flips, the names are distinct and new after the legs of the state. -/
def PassNames (Kt : OpenKit) (st : OState D) (r : D) (yf ys : List ℕ) : Prop :=
  yf.map st.ltr = intervalWord Kt (st.fringes (st.S.left r)) ∧
    ys.map st.ltr = (intervalWord Kt (st.fringes (st.S.left r))).map flipLetter ∧ (yf ++ ys).Nodup ∧
    ∀ n ∈ st.legs, n ∉ yf ∧ n ∉ ys

/-- **One choice of names for the pass at `r`**, in the normal form for the pass (`passNames_spec`). -/
def OState.passNames (Kt : OpenKit) (st : OState D) (r : D) : List ℕ × List ℕ :=
  Classical.epsilon fun y : List ℕ × List ℕ => PassNames Kt (st.passNorm r) r y.1 y.2

section Pass

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D}

include inv in
/-- **The pass with given names** (`StateInv.passCorner` with the names given): for names meeting `PassNames` in the
normal form for the pass, the pass has the data of a pass, keeps the invariant and the value. -/
theorem StateInv.passNext_of_names (laws : KitLaws Kt letters decs) (hv : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post)
    (hr : r ∈ ds) (hbr : st.black r = true) (hne : st.S.right r ≠ st.S.left r)
    (hloop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)) {yf ys : List ℕ}
    (hn : PassNames Kt (st.passNorm r) r yf ys) :
    PassData Kt (st.passNorm r) pre post v₀ ds T₀ r yf ys ∧
      StateInv Kt letters decs PM ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys) ∧
      ∀ m₁ m₂ : ℕ, ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have inv₁ := inv.passNorm r
  obtain ⟨preB, postB, L, hB⟩ := inv.passNorm_face r hbr hne
  have dat : PassData Kt (st.passNorm r) pre post v₀ ds T₀ r yf ys :=
    { verts := hv
      mem := hr
      black := hbr
      face := ⟨preB, postB, L, hB⟩
      loop := hloop
      white := OState.passNorm_white r
      letters_f := hn.1
      letters_s := hn.2.1
      nodup := hn.2.2.1
      fresh := hn.2.2.2 }
  exact ⟨dat, inv₁.passNext dat laws, fun m₁ m₂ =>
    (OState.value_passNext inv₁ dat laws (inv.leaves_pass laws _ _) m₁ m₂).trans (OState.value_passNorm inv r m₁ m₂)⟩

include inv in
/-- **Names for a pass exist**, and `OState.passNames` is one choice of them. -/
theorem StateInv.passNames_spec (laws : KitLaws Kt letters decs) (hf : Supply st.ltr)
    (hv : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hr : r ∈ ds) (hbr : st.black r = true)
    (hne : st.S.right r ≠ st.S.left r) (hloop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)) :
    PassNames Kt (st.passNorm r) r (st.passNames Kt r).1 (st.passNames Kt r).2 := by
  obtain ⟨yf, ys, dat, -⟩ := inv.exists_pass laws hf hv hr hbr hne hloop
  exact Classical.epsilon_spec (p := fun y : List ℕ × List ℕ => PassNames Kt (st.passNorm r) r y.1 y.2)
    ⟨(yf, ys), dat.letters_f, dat.letters_s, dat.nodup, dat.fresh⟩

end Pass

/-! ### One expansion in the normal form -/

section NFTerms

/-- **An expansion of the state `t` on the word `Y` in the normal form**: at every valid assignment `t` is the sum of
the states of the terms, each with its currents in the banks and a generated map natural for both strands. -/
def NFExpansion (dim : ℕ → ℕ) (q : ℕ) (pass : Bool → Blocks ℂ) (bank : Bool → Letter → Prop)
    (vac : Letter → ℕ → ℂ) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (Y : Word) (t : List ℕ → ℂ)
    (terms : List NFTerm) : Prop :=
  (∀ y, Valid dim Y y → t y = (terms.map fun τ => τ.state dim vac y).sum) ∧
    ∀ τ ∈ terms, (∀ M ∈ τ.B, bank true M) ∧ (∀ M ∈ τ.A, bank false M) ∧ GenMap τ.word Y τ.J ∧
      ∀ sh, IsNaturalMap dim q (pass sh) τ.word Y τ.J

/-- **One expansion in the normal form** of the state `t` on the word `Y` (`nfTerms_spec`). -/
def nfTerms (dim : ℕ → ℕ) (q : ℕ) (pass : Bool → Blocks ℂ) (bank : Bool → Letter → Prop)
    (vac : Letter → ℕ → ℂ) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (Y : Word) (t : List ℕ → ℂ) :
    List NFTerm :=
  Classical.epsilon (NFExpansion dim q pass bank vac GenMap Y t)

theorem nfTerms_spec {dim : ℕ → ℕ} {q : ℕ} {pass : Bool → Blocks ℂ} {bank : Bool → Letter → Prop}
    {vac : Letter → ℕ → ℂ} {GenSt : Word → (List ℕ → ℂ) → Prop}
    {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop} (h : OldNF dim q pass bank vac GenSt GenMap)
    {Y : Word} {t : List ℕ → ℂ} (ht : GenSt Y t) :
    NFExpansion dim q pass bank vac GenMap Y t (nfTerms dim q pass bank vac GenMap Y t) :=
  Classical.epsilon_spec (h Y t ht)

end NFTerms

/-! ### The data of a host visit -/

/-- **One choice of the data of a host visit** of the stack `ps` on the stem of the corner `q` of the record
`⟨vQ, dsQ, …⟩`: the host listed from `left q`, the sides at its fringes and at its corners
(`StateInv.visitChoice_spec`). -/
def OState.visitChoice (st : OState D) (pre post : List (VRec D)) (vQ : D) (dsQ : List D) (T₀ : CTree) (q : D)
    (ps : StripStack) : List D × (D → List (List ℕ × List ℕ)) × (D → Option (List ℕ × List ℕ)) :=
  @Classical.epsilon _ ⟨([], fun _ => [], fun _ => none)⟩ fun x =>
    VisitData (st.hostFrom (st.S.left q)) ⟨pre, post, vQ, dsQ, T₀, q, ps, x.1, x.2.1, x.2.2⟩

theorem StateInv.visitChoice_spec {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : PlaneMaps Kt.dim ℂ} {st : OState D} (inv : StateInv Kt letters decs PM st) (hf : Supply st.ltr)
    {pre post : List (VRec D)} {vQ : D} {dsQ : List D} {T₀ : CTree} {q : D} {ps : StripStack} {L : List D}
    (hverts : st.verts = pre ++ ⟨vQ, dsQ, T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))⟩ :: post)
    (hq : q ∈ dsQ) (hb : st.black q = true) (hs : st.C.shore q = true) (hL : L ∈ st.blacks)
    (hqL : st.S.left q ∈ L) (hne : ∃ e ∈ L, st.fringes e ≠ [] ∨ st.S.right e ≠ q) :
    VisitData (st.hostFrom (st.S.left q)) ⟨pre, post, vQ, dsQ, T₀, q, ps,
      (st.visitChoice pre post vQ dsQ T₀ q ps).1, (st.visitChoice pre post vQ dsQ T₀ q ps).2.1,
      (st.visitChoice pre post vQ dsQ T₀ q ps).2.2⟩ := by
  obtain ⟨L', fsd, csd, dat⟩ := inv.exists_visit hf hverts hq hb hs hL hqL hne
  exact Classical.epsilon_spec (p := fun x : List D × (D → List (List ℕ × List ℕ)) × (D → Option (List ℕ × List ℕ)) =>
    VisitData (st.hostFrom (st.S.left q)) ⟨pre, post, vQ, dsQ, T₀, q, ps, x.1, x.2.1, x.2.2⟩) ⟨(L', fsd, csd), dat⟩

end SymPlGH.Decision.Even.Open
