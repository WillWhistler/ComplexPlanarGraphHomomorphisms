module

public import SymPlGH.Decision.Even.Open.StateLeafNext

/-!
# The white leaf petal as a transition of the open induction

The unshaded doubled leaf (Lemma 14.11), on the open state. At a white leaf petal
(`WLPAt`) the hub is cleared (`WLPAt.clear`) and the records are listed as the move reads them, the petal read
through itself (`LeafData`); the map of the petal, read from the cut just before the stack of `P_i`, is split into the
terms of its normal form (`OState.value_split_disk`), and for each term the hub of either shore reads the term as
`Σ_m L(·, m) ω(m)` with `L` natural and the emission law of the folded emission (`NFTerm.leafData`), so that the move
keeps the invariant and the value (`LeafData.termNext`). The states after the moves live on the darts of the cut of
the leaf, have as many black faces, and their values sum to the value (`WLPAt.transition`, `wlpTransitions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Lists -/

/-- A list of a cycle starting at a point that it moves continues with the image of that point. -/
theorem IsCycleList.cons_next {α : Type} {p : Equiv.Perm α} {a : α} {l : List α} (h : IsCycleList p (a :: l))
    (h₁ : p a ≠ a) : ∃ rest, l = p a :: rest := by
  rcases l with _ | ⟨b, l⟩
  · exfalso
    apply h₁
    have := h.2.2 0 (by simp)
    simpa using this
  · have hb : p a = b := by
      have := h.2.2 0 (by simp)
      have e : (0 + 1) % (a :: b :: l).length = 1 := Nat.mod_eq_of_lt (by simp)
      simp only [e] at this
      simpa using this
    exact ⟨l, by rw [hb]⟩

/-- A list turned by `k` and turned back by its length less `k` is itself. -/
theorem drop_take_rotate_back {α : Type} (l : List α) (k : ℕ) :
    (l.drop k ++ l.take k).drop ((l.drop k ++ l.take k).length - k) ++
      (l.drop k ++ l.take k).take ((l.drop k ++ l.take k).length - k) = l := by
  by_cases hk : k ≤ l.length
  · have hlen : (l.drop k ++ l.take k).length - k = (l.drop k).length := by
      simp only [List.length_append, List.length_drop, List.length_take]
      omega
    rw [hlen, List.drop_left, List.take_left, List.take_append_drop]
  · have h₁ : l.drop k = [] := List.drop_of_length_le (by omega)
    have h₂ : l.take k = l := List.take_of_length_le (by omega)
    rw [h₁, h₂, List.nil_append, show l.length - k = 0 by omega, List.drop_zero, List.take_zero, List.append_nil]

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The petal of a state with the data of the move -/

section Leaf

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- The vertex of the petal carries no mark. -/
theorem LeafData.not_marked : ¬ st.markedP pl.d := by
  rintro ⟨v, hv, hdv, hm⟩
  have hvU : v = st.lpU pl := inv.record_unique v hv _ dat.memU (by simpa [recordHas] using hdv)
    (by simp [recordHas, OState.lpU])
  rw [hvU] at hm
  have hit : (st.lpU pl).tree.items = pl.Tu.legs.map Sum.inl := items_of_leaves_nil (dat.u_legs inv).2
  rw [hit] at hm
  rcases hm with hm | hm
  · exact inr_not_mem_map_inl _ _ hm
  · exact inr_not_mem_map_inl _ _ hm

include inv dat in
/-- **The data of the move in a state give the leaf petal at `d`.** -/
theorem LeafData.leafAt (h₁ : TwoDartCycle st.S.left pl.d)
    (h₂ : st.S.left (st.S.right pl.d) = st.S.right (st.S.left pl.d)) : LeafAt st.S st.OuterP st.markedP pl.d :=
  ⟨h₁, dat.not_marked inv, h₂, inv.not_outer_of_white (w := ⟨[st.lpR₂ pl, pl.d], pl.petal⟩)
    (by rw [dat.whites]; exact List.mem_cons_self) (by simp)⟩

include inv dat in
/-- **The word read by the petal**: the word of the interval, then the dual of the word of the stack of `P_i`. -/
theorem LeafData.petal_word : st.legWord (itemLegs (st.deco.reading [st.lpR₂ pl, pl.d])) =
    intervalWord Kt (st.lpInterval pl) ++ WordNode.dualWord (stackWord pl.ps) := by
  rw [dat.petal_reading inv, show st.legWord (intervalLegs (st.lpInterval pl) ++ stackFirst pl.ps) =
    st.legWord (intervalLegs (st.lpInterval pl)) ++ (stackFirst pl.ps).map st.ltr from List.map_append,
    ← dat.intervalWord_eq inv, (stack_sides_read (inv.stack_first dat.mem_h).2).1]

include inv dat in
/-- The interval word is as long as the legs of the interval. -/
theorem LeafData.intervalWord_length : (intervalWord Kt (st.lpInterval pl)).length =
    (intervalLegs (st.lpInterval pl)).length := by
  rw [dat.intervalWord_eq inv, OState.legWord, List.length_map]

end Leaf

/-! ### The term of the petal -/

section Term

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The term of the petal at a hub of the shore `s`**: the state of a term `J(ω_B ⊗ ω_A)` of the normal form on `Y` is `Σ_m L(·, m) ω(m)`, `L` natural
for the passage of `s` (the vacuum of the other shore fed into `J`, transparent for `s`) and `ω` the vacuum of the
current `Aw` of the shore `s`; the folded emission gives `h^{Aw}_{xx} ω = c · dec(x)` for a listed decoder of the
shore
`s` on new names `n` carrying the dual letter of the current (none without a current), and the emitted state `c · L`
is plane. -/
theorem NFTerm.leafData (wl : WhiteLaws Kt decs PM bank vac GenMap) (s : Bool) {ltr : ℕ → Letter}
    (hsup : Supply ltr) (avoid u : List ℕ) (hu : u.Nodup) {Y : Word} {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N) (hgen : GenMap τ.word Y τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word Y τ.J) :
    ∃ (L : List ℕ → List ℕ → ℂ) (ω : List ℕ → ℂ) (Aw : Word) (c : ℂ) (dec : ℕ → List ℕ → ℂ) (Tdec : List CTree)
      (n : List ℕ),
      (∀ z, τ.state Kt.dim vac z = sumOver Kt.dim Aw fun m => L z m * ω m) ∧
      IsNaturalMap Kt.dim Kt.q (Kt.pass s) Aw Y L ∧
      (∀ x < Kt.q, ∀ m', Valid Kt.dim Aw m' →
        sumOver Kt.dim Aw (fun m => wordBlock Kt.q (Kt.pass s) Aw x x m' m * ω m) = c * dec x m') ∧
      PM.mem (Y ++ Aw.map fun N => (N.1, !N.2)) (fun l => c * L (l.take Y.length) (l.drop Y.length)) ∧
      ((Tdec = [] ∧ n = [] ∧ ∀ x l, dec x l = 1) ∨ ∃ dd ∈ decs s, Tdec = [.decoder dd n] ∧
        Kt.decWord s dd = n.map ltr ∧ ∀ x l, dec x l = Kt.decEntry s dd x l) ∧
      (u ++ n).Nodup ∧ (∀ x ∈ avoid, x ∉ n) ∧ n.map ltr = Aw.map fun N => (N.1, !N.2) := by
  -- the emission law without a current
  have emit0 : ∀ (h : Blocks ℂ) (x : ℕ) (m' : List ℕ), Valid Kt.dim [] m' →
      sumOver Kt.dim [] (fun m => wordBlock Kt.q h [] x x m' m * vacProd vac [] m) =
        1 * (fun _ _ => (1 : ℂ)) x m' := by
    intro h x m' vm'
    cases vm'
    simp [sumOver, wordBlock, vacProd]
  cases s with
  | false =>
      set L : List ℕ → List ℕ → ℂ := fun z m => sumOver Kt.dim τ.B.toList fun b =>
        τ.J z (b ++ m) * vacProd vac τ.B.toList b with hL
      have natB : IsNaturalState Kt.dim Kt.q (Kt.pass false) τ.B.toList (vacProd vac τ.B.toList) :=
        vacProd_natural vac τ.B fun N hN => by simpa using wl.vacOpp true N (hB N hN)
      have nat_l := isNaturalMap_feed τ.B.toList τ.A.toList Y τ.J (vacProd vac τ.B.toList) (hnat false) natB
      rcases hτ : τ.A with _ | N
      · refine ⟨L, vacProd vac [], [], 1, fun _ _ => 1, [], [], fun z => ?_, ?_,
          fun x _ m' vm' => emit0 _ x m' vm', ?_, .inl ⟨rfl, rfl, fun _ _ => rfl⟩, by simpa using hu, by simp, rfl⟩
        · rw [NFTerm.state_feedA, hτ]
          rfl
        · rw [hτ] at nat_l
          exact nat_l
        · have hE := wl.emitL Y τ hgen hB hA 1
          rw [hτ] at hE
          exact hE
      · obtain ⟨dd, hdd, hw, cN, -, hlaw⟩ := wl.fold false N (hA N (by rw [hτ]; rfl))
        obtain ⟨n, hn, hfr, hnl⟩ := hsup.allocate avoid [(N.1, !N.2)] u hu
        refine ⟨L, vacProd vac [N], [N], cN, Kt.decEntry false dd, [.decoder dd n], n, fun z => ?_, ?_,
          fun x hx m' vm' => emit_of_foldedEmission false N vac dd cN hlaw x hx m' vm', ?_,
          .inr ⟨dd, hdd, rfl, hw.trans hnl.symm, fun _ _ => rfl⟩, hn, hfr, hnl⟩
        · rw [NFTerm.state_feedA, hτ]
          rfl
        · rw [hτ] at nat_l
          exact nat_l
        · have hE := wl.emitL Y τ hgen hB hA cN
          rw [hτ] at hE
          exact hE
  | true =>
      set L : List ℕ → List ℕ → ℂ := fun z m => sumOver Kt.dim τ.A.toList fun a =>
        τ.J z (m ++ a) * vacProd vac τ.A.toList a with hL
      have natA : IsNaturalState Kt.dim Kt.q (Kt.pass true) τ.A.toList (vacProd vac τ.A.toList) :=
        vacProd_natural vac τ.A fun N hN => by simpa using wl.vacOpp false N (hA N hN)
      have nat_l := isNaturalMap_feedRight τ.B.toList τ.A.toList Y τ.J (vacProd vac τ.A.toList) (hnat true) natA
      rcases hτ : τ.B with _ | M
      · refine ⟨L, vacProd vac [], [], 1, fun _ _ => 1, [], [], fun z => ?_, ?_,
          fun x _ m' vm' => emit0 _ x m' vm', ?_, .inl ⟨rfl, rfl, fun _ _ => rfl⟩, by simpa using hu, by simp, rfl⟩
        · rw [NFTerm.state_feedB, hτ]
          rfl
        · rw [hτ] at nat_l
          exact nat_l
        · have hE := wl.emitR Y τ hgen hB hA 1
          rw [hτ] at hE
          exact hE
      · obtain ⟨dd, hdd, hw, cM, -, hlaw⟩ := wl.fold true M (hB M (by rw [hτ]; rfl))
        obtain ⟨n, hn, hfr, hnl⟩ := hsup.allocate avoid [(M.1, !M.2)] u hu
        refine ⟨L, vacProd vac [M], [M], cM, Kt.decEntry true dd, [.decoder dd n], n, fun z => ?_, ?_,
          fun x hx m' vm' => emit_of_foldedEmission true M vac dd cM hlaw x hx m' vm', ?_,
          .inr ⟨dd, hdd, rfl, hw.trans hnl.symm, fun _ _ => rfl⟩, hn, hfr, hnl⟩
        · rw [NFTerm.state_feedB, hτ]
          rfl
        · rw [hτ] at nat_l
          exact nat_l
        · have hE := wl.emitR Y τ hgen hB hA cM
          rw [hτ] at hE
          exact hE

end Term

/-! ### One term of the petal -/

/-! ### The term of the petal, as data -/

section TermData

/-- **The data of the term of the petal** (`NFTerm.leafData`), for a choice
`x = (L, ω, Aw, c, dec, Tdec, n)`: the state of the term is `Σ_m L(·, m) ω(m)`, `L` natural for the passage of `s`,
the folded emission `h^{Aw}_{xx} ω = c · dec(x)`, the emitted state plane, the decoder listed on new names `n` carrying
the dual letters of the current. -/
def LeafTermOK (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ) (s : Bool)
    (ltr : ℕ → Letter) (avoid u : List ℕ) (Y : Word) (τ : NFTerm) (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ) : Prop :=
  (∀ z, τ.state Kt.dim vac z = sumOver Kt.dim x.2.2.1 fun m => x.1 z m * x.2.1 m) ∧
    IsNaturalMap Kt.dim Kt.q (Kt.pass s) x.2.2.1 Y x.1 ∧
    (∀ y < Kt.q, ∀ m', Valid Kt.dim x.2.2.1 m' →
      sumOver Kt.dim x.2.2.1 (fun m => wordBlock Kt.q (Kt.pass s) x.2.2.1 y y m' m * x.2.1 m) =
        x.2.2.2.1 * x.2.2.2.2.1 y m') ∧
    PM.mem (Y ++ x.2.2.1.map fun N => (N.1, !N.2))
      (fun l => x.2.2.2.1 * x.1 (l.take Y.length) (l.drop Y.length)) ∧
    ((x.2.2.2.2.2.1 = [] ∧ x.2.2.2.2.2.2 = [] ∧ ∀ y l, x.2.2.2.2.1 y l = 1) ∨
      ∃ dd ∈ decs s, x.2.2.2.2.2.1 = [.decoder dd x.2.2.2.2.2.2] ∧ Kt.decWord s dd = x.2.2.2.2.2.2.map ltr ∧
        ∀ y l, x.2.2.2.2.1 y l = Kt.decEntry s dd y l) ∧
    (u ++ x.2.2.2.2.2.2).Nodup ∧ (∀ y ∈ avoid, y ∉ x.2.2.2.2.2.2) ∧
    x.2.2.2.2.2.2.map ltr = x.2.2.1.map fun N => (N.1, !N.2)

/-- **One choice of the data of the term of the petal** (`leafTermData_spec`). -/
def leafTermData (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ) (s : Bool)
    (ltr : ℕ → Letter) (avoid u : List ℕ) (Y : Word) (τ : NFTerm) : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ :=
  @Classical.epsilon _ ⟨(fun _ _ => 0, fun _ => 0, [], 0, fun _ _ => 0, [], [])⟩
    (LeafTermOK Kt decs PM vac s ltr avoid u Y τ)

theorem leafTermData_spec {Kt : OpenKit} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ}
    {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop} (wl : WhiteLaws Kt decs PM bank vac GenMap) (s : Bool)
    {ltr : ℕ → Letter} (hsup : Supply ltr) (avoid u : List ℕ) (hu : u.Nodup) {Y : Word} {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N) (hgen : GenMap τ.word Y τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word Y τ.J) :
    LeafTermOK Kt decs PM vac s ltr avoid u Y τ (leafTermData Kt decs PM vac s ltr avoid u Y τ) := by
  obtain ⟨L, ω, Aw, c, dec, Tdec, n, h⟩ := NFTerm.leafData wl s hsup avoid u hu hB hA hgen hnat
  exact Classical.epsilon_spec (p := LeafTermOK Kt decs PM vac s ltr avoid u Y τ) ⟨(L, ω, Aw, c, dec, Tdec, n), h⟩

/-- The map of the petal for the term `τ`, read from the cut before the stack of `P_i`. -/
def OState.lpTermMap (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (pl : LeafPlan D) (τ : NFTerm) :
    List ℕ → ℂ := fun l =>
  τ.state Kt.dim vac (l.drop (intervalLegs (c.lpInterval pl)).length ++ l.take (intervalLegs (c.lpInterval pl)).length)

/-- The data of the term `τ` of the petal of `c` with the plan `pl`. -/
def OState.lpTermData (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    (c : OState D) (pl : LeafPlan D) (τ : NFTerm) : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ :=
  leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ

/-- **The plan of the move for the term `τ`** of the petal. -/
def OState.lpTermPlan (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    (c : OState D) (pl : LeafPlan D) (τ : NFTerm) : LeafPlan D :=
  { pl with
    petal := c.lpTermMap Kt vac pl τ
    restW := pl.restW.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], c.lpTermMap Kt vac pl τ⟩
      else w)
    Tdec := (c.lpTermData Kt decs PM vac pl τ).2.2.2.2.2.1
    n := (c.lpTermData Kt decs PM vac pl τ).2.2.2.2.2.2
    L := (c.lpTermData Kt decs PM vac pl τ).1
    c := (c.lpTermData Kt decs PM vac pl τ).2.2.2.1
    Aw := (c.lpTermData Kt decs PM vac pl τ).2.2.1
    ω := (c.lpTermData Kt decs PM vac pl τ).2.1
    dec := (c.lpTermData Kt decs PM vac pl τ).2.2.2.2.1 }

/-- **The state after the move for the term `τ`** of the petal (Lemma 14.11): the petal reads the state of the term,
and the move is done (`OState.lpNext`). -/
def OState.lpTermNext (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    (c : OState D) (pl : LeafPlan D) (τ : NFTerm) (move : LeafAt c.S c.OuterP c.markedP pl.d) :
    OState (move.cut c.C).Dart :=
  (c.withDisk [c.lpR₂ pl, pl.d] (c.lpTermMap Kt vac pl τ)).lpNext (pl := c.lpTermPlan Kt decs PM vac pl τ) Kt move

end TermData

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **One term of the petal**: when the petal of a state with the data of the move reads
the state of a term `J(ω_B ⊗ ω_A)` of the normal form of its map, read from the cut just before the stack of `P_i`
and turned back to the reading of the petal, the state after the move has the invariant, as many black faces, and the
same value. -/
theorem LeafData.lpTermNext_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {c : OState D} (hc : OpenInv Kt letters decs PM c) {pl : LeafPlan D} (dat : LeafData Kt decs c pl)
    (bare : pl.n = []) (move : LeafAt c.S c.OuterP c.markedP pl.d) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word
      (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J) :
    OpenInv Kt letters decs PM (c.lpTermNext Kt decs PM vac pl τ move) ∧ (c.lpTermNext Kt decs PM vac pl τ move).blacks.length = c.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [c.lpR₂ pl, pl.d] (fun l => τ.state Kt.dim vac
        (l.drop (intervalLegs (c.lpInterval pl)).length ++ l.take (intervalLegs (c.lpInterval pl)).length))).value
          Kt m₁ m₂ = (c.lpTermNext Kt decs PM vac pl τ move).value Kt m₁ m₂ := by
  have inv := hc.inv
  have ndy : pl.y'.Nodup := by
    have := dat.nodup
    rw [bare, List.append_nil] at this
    exact this
  obtain ⟨hst, nat_l, emit, hEm, hdec, hnd, hfr, hnl⟩ :=
    leafTermData_spec wl (c.lpS pl) hc.supply c.legs pl.y' ndy hB hA hgen hnat
  set L := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).1 with hLdef
  set ω := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.1 with hωdef
  set Aw := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.2.1 with hAwdef
  set cc := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.2.2.1 with hccdef
  set dec := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.2.2.2.1 with hdecdef
  set Tdec := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.2.2.2.2.1 with hTdecdef
  set n := (leafTermData Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
    (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ).2.2.2.2.2.2 with hndef
  set k := (intervalLegs (c.lpInterval pl)).length with hk
  set Rτ : List ℕ → ℂ := fun l => τ.state Kt.dim vac (l.drop k ++ l.take k) with hRτ
  -- the petal reads the state of the term
  have hRmem : PM.mem (c.legWord (itemLegs (c.deco.reading [c.lpR₂ pl, pl.d]))) Rτ := by
    have hrot := PM.rot (nfState_mem wl.emitL wl.vacPlane hgen hB hA)
    rw [dat.intervalWord_length inv] at hrot
    rw [dat.petal_word inv]
    exact hrot
  have hs := hc.withDisk hRmem
  -- the plan of the term
  set plτ : LeafPlan D := { pl with
    petal := Rτ, restW := pl.restW.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], Rτ⟩ else w),
    Tdec := Tdec, n := n, L := L, c := cc, Aw := Aw, ω := ω, dec := dec } with hplτ
  have datτ : LeafData Kt decs (c.withDisk [c.lpR₂ pl, pl.d] Rτ) plτ := {
    verts := dat.verts
    blacks := dat.blacks
    whites := by
      show c.whites.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], Rτ⟩ else w) = _
      rw [dat.whites, List.map_cons, ite_eq_left rfl]
      rfl
    dec := hdec
    petal_eq := fun l => hst _
    nodup := hnd
    fresh := fun m hm h => by
      rcases List.mem_append.mp hm with hm | hm
      · exact dat.fresh m (List.mem_append_left _ hm) h
      · exact hfr m h hm
    letters_y := dat.letters_y }
  -- the new legs of the decoder have the dimensions of the current
  have hnfst : plτ.n.map (fun m => ((c.withDisk [c.lpR₂ pl, pl.d] Rτ).ltr m).1) = plτ.Aw.map Prod.fst := by
    show n.map (fun m => (c.ltr m).1) = Aw.map Prod.fst
    have h₁ : n.map (fun m => (c.ltr m).1) = (n.map c.ltr).map Prod.fst := by rw [List.map_map]; rfl
    have h₂ : Aw.map Prod.fst = (Aw.map fun N => (N.1, !N.2)).map Prod.fst := by rw [List.map_map]; rfl
    rw [h₁, h₂, hnl]
  -- the emitted state is plane
  have hE : plτ.EmitMem (c.withDisk [c.lpR₂ pl, pl.d] Rτ) Kt PM := by
    show PM.mem (WordNode.dualWord (stackWord pl.ps) ++ c.legWord (pl.y' ++ n)) fun l =>
      cc * L (l.take ((stackWord pl.ps).length + pl.y'.length)) (l.drop ((stackWord pl.ps).length + pl.y'.length))
    have hY : (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)).length =
        (stackWord pl.ps).length + pl.y'.length := by
      rw [List.length_append, length_dualWord, ← dat.letters_y]
      simp [OState.legWord]
    rw [hY] at hEm
    have hw : c.legWord (pl.y' ++ n) = intervalWord Kt (c.lpInterval pl) ++ Aw.map fun N => (N.1, !N.2) := by
      rw [← dat.letters_y, ← hnl]
      simp only [OState.legWord, List.map_append]
    rw [hw, ← List.append_assoc]
    exact hEm
  have move' : LeafAt (c.withDisk [c.lpR₂ pl, pl.d] Rτ).S (c.withDisk [c.lpR₂ pl, pl.d] Rτ).OuterP
      (c.withDisk [c.lpR₂ pl, pl.d] Rτ).markedP plτ.d := move
  refine ⟨OpenInv.lpNext hs datτ move' hE, ?_,
    fun m₁ m₂ => OState.value_lpNext hs.inv datτ move' laws hnfst nat_l emit m₁ m₂⟩
  show ((plτ.Fr :: plτ.restB).map (pullList (move'.cut (c.withDisk [c.lpR₂ pl, pl.d] Rτ).C).flag)).length =
    c.blacks.length
  rw [dat.blacks]
  simp [hplτ]

/-- **One term of the petal**: when the petal of a state with the data of the move reads
the state of a term `J(ω_B ⊗ ω_A)` of the normal form of its map, read from the cut just before the stack of `P_i`
and turned back to the reading of the petal, the state after the move has the invariant, as many black faces, and the
same value. -/
theorem LeafData.termNext (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {c : OState D} (hc : OpenInv Kt letters decs PM c) {pl : LeafPlan D} (dat : LeafData Kt decs c pl)
    (bare : pl.n = []) (move : LeafAt c.S c.OuterP c.markedP pl.d) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word
      (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J) :
    ∃ sf : OState (move.cut c.C).Dart, OpenInv Kt letters decs PM sf ∧ sf.blacks.length = c.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [c.lpR₂ pl, pl.d] (fun l => τ.state Kt.dim vac
        (l.drop (intervalLegs (c.lpInterval pl)).length ++ l.take (intervalLegs (c.lpInterval pl)).length))).value
          Kt m₁ m₂ = sf.value Kt m₁ m₂ :=
  ⟨_, dat.lpTermNext_spec laws wl hc bare move hB hA hgen hnat⟩

/-! ### The white leaf petal as transitions -/


end Step

/-! ### The white leaf petal, as definitions -/

section WLPDefs

namespace OState

variable (st : OState D) (d : D)

/-- The cleared state of the petal on the map of the state. -/
def wlpBase : OState D := (st.wlpClear d).rebase st.base

/-- The record of the hub, cleared. -/
def wlpH : VRec D := ⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: (st.wlpRecH d).1,
  .copy (CForest.ofList (stackOn (st.wlpPs d) (.leaf ((st.wlpClear d).cname (st.S.left⁻¹ (st.S.right d)))) ::
    (st.wlpParts d).2.2))⟩

/-- The record of the vertex of the petal. -/
def wlpU : VRec D := ⟨d, [st.S.left d], st.wlpTreeU d⟩

/-- The other records. -/
def wlpRestV : List (VRec D) :=
  (listSplit ((listSplit (st.wlpBase d).verts (st.wlpH d)).1 ++ (listSplit (st.wlpBase d).verts (st.wlpH d)).2)
      (st.wlpU d)).1 ++
    (listSplit ((listSplit (st.wlpBase d).verts (st.wlpH d)).1 ++ (listSplit (st.wlpBase d).verts (st.wlpH d)).2)
      (st.wlpU d)).2

/-- The black face of `right d`. -/
def wlpL₀ : List D := @Classical.epsilon _ ⟨[]⟩ fun L => L ∈ (st.wlpBase d).blacks ∧ st.S.right d ∈ L

/-- The black face of `right d` after `right d` and `left d`. -/
def wlpFr : List D := ((st.wlpL₀ d).rotate (turnTo (st.S.right d) (st.wlpL₀ d))).tail.tail

/-- The other black faces, listed from `right d` when they hold it. -/
def wlpRestB : List (List D) :=
  (listSplit ((st.wlpBase d).blacks.map fun L => L.rotate (turnTo (st.S.right d) L))
      (st.S.right d :: st.S.left d :: st.wlpFr d)).1 ++
    (listSplit ((st.wlpBase d).blacks.map fun L => L.rotate (turnTo (st.S.right d) L))
      (st.S.right d :: st.S.left d :: st.wlpFr d)).2

/-- The petal among the white faces. -/
def wlpW₁ : WRec D := @Classical.epsilon _ ⟨⟨[], fun _ => 0⟩⟩ fun w => w ∈ (st.wlpBase d).whites ∧
  (w.ds = [d, st.S.right (st.S.left d)] ∨ w.ds = [st.S.right (st.S.left d), d])

/-- The petal listed from `right (left d)`. -/
def wlpPetal : WRec D :=
  (st.wlpW₁ d).rotate (st.wlpBase d).deco (turnTo (st.S.right (st.S.left d)) (st.wlpW₁ d).ds)

/-- The other white faces, listed from `right (left d)` when they hold it. -/
def wlpRestW : List (WRec D) :=
  (listSplit ((st.wlpBase d).whites.map fun w => w.rotate (st.wlpBase d).deco (turnTo (st.S.right (st.S.left d)) w.ds))
      (st.wlpPetal d)).1 ++
    (listSplit ((st.wlpBase d).whites.map fun w =>
      w.rotate (st.wlpBase d).deco (turnTo (st.S.right (st.S.left d)) w.ds)) (st.wlpPetal d)).2

/-- **The normal form of the petal** (Lemma 14.11): the hub and the vertex of the petal first, the black face of
`right d` first, the petal first. -/
def wlpNorm : OState D :=
  (st.wlpBase d).withRecords (st.wlpH d :: st.wlpU d :: st.wlpRestV d)
    ((st.S.right d :: st.S.left d :: st.wlpFr d) :: st.wlpRestB d) (st.wlpPetal d :: st.wlpRestW d)

/-- The interval of the petal in its normal form. -/
def wlpInterval : List (Bool × CTree) :=
  (st.wlpNorm d).fringes ((st.wlpNorm d).S.right d) ++ ((st.wlpNorm d).C.shore d, st.wlpTreeU d) ::
    (st.wlpNorm d).fringes ((st.wlpNorm d).S.left d)

/-- **New names for the interval** of the petal. -/
def wlpY' (Kt : OpenKit) : List ℕ :=
  Classical.epsilon fun y' : List ℕ => ([] ++ y').Nodup ∧ (∀ x ∈ (st.wlpNorm d).legs, x ∉ y') ∧
    y'.map (st.wlpNorm d).ltr = intervalWord Kt (st.wlpInterval d)

/-- **The plan of the move of the petal**, the petal read through itself. -/
def wlpPlan (Kt : OpenKit) : LeafPlan D :=
  ⟨d, (st.wlpRecH d).1, st.wlpPs d, (st.wlpParts d).2.2, st.wlpTreeU d, st.wlpRestV d, st.wlpFr d, st.wlpRestB d,
    (st.wlpPetal d).R, st.wlpRestW d, [], [], st.wlpY' d Kt,
    fun z _ => (st.wlpPetal d).R (z.drop (z.length - (intervalLegs (st.wlpInterval d)).length) ++
      z.take (z.length - (intervalLegs (st.wlpInterval d)).length)), 1, [], fun _ => 1, fun _ _ => 1⟩

/-- **The terms of the unshaded doubled leaf** (Lemma 14.11): one expansion in the normal form of the map of the
petal, read from the cut just before the stack of `P_i`. -/
def wlpTerms (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) : List NFTerm :=
  nfTerms Kt.dim Kt.q Kt.pass bank vac GenMap
    (WordNode.dualWord (stackWord (st.wlpPs d)) ++ intervalWord Kt (st.wlpInterval d))
    (fun l => (st.wlpPetal d).R (l.drop (WordNode.dualWord (stackWord (st.wlpPs d))).length ++
      l.take (WordNode.dualWord (stackWord (st.wlpPs d))).length))

/-- The normal form with no records and no pieces, where the leaf move applies to any dart. -/
def wlpJunk : OState D := { st.wlpNorm d with pieces := [], verts := [] }

theorem wlpJunk_leafAt (h : WLPAt st d) :
    LeafAt (st.wlpJunk d).S (st.wlpJunk d).OuterP (st.wlpJunk d).markedP d := by
  refine ⟨h.move.1, ?_, h.move.2.2.1, ?_⟩
  · rintro ⟨v, hv, -⟩
    exact List.not_mem_nil hv
  · rintro ⟨L, hL, -⟩
    exact List.not_mem_nil hL

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The state after the unshaded doubled leaf for the term `τ`** (Lemma 14.11): the move of the petal of the normal
form for the term (`OState.lpTermNext`), on the darts of the cut of the leaf. (Under the invariant the leaf move
applies to the normal form; the other branch is never taken.) -/
def wlpUNext (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    (h : WLPAt st d) (τ : NFTerm) : OState (h.move.cut st.C).Dart :=
  if hm : LeafAt (st.wlpNorm d).S (st.wlpNorm d).OuterP (st.wlpNorm d).markedP d then
    (st.wlpNorm d).lpTermNext Kt decs PM vac (st.wlpPlan d Kt) τ hm
  else (st.wlpJunk d).lpTermNext Kt decs PM vac (st.wlpPlan d Kt) τ (st.wlpJunk_leafAt d h)

end OState

/-- **The states after the unshaded doubled leaf** (Lemma 14.11): one for each term of the petal. -/
def WLPAt.nextStates (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (bank : Bool → Letter → Prop)
    (vac : Letter → ℕ → ℂ) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) {st : OState D} {d : D}
    (h : WLPAt st d) : List (OState (h.move.cut st.C).Dart) :=
  (st.wlpTerms d Kt bank vac GenMap).map (st.wlpUNext d Kt decs PM vac h)

end WLPDefs

section Step2

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

set_option maxHeartbeats 4000000 in
/-- **The unshaded doubled leaf for any expansion of the petal** (Lemma 14.11): for terms expanding the map of the
petal, read from the cut just before the stack of `P_i`, the states `wlpUNext` of the terms have the invariant and as
many black faces, and their values sum to the value. -/
theorem WLPAt.terms_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d) (terms : List NFTerm)
    (hT : PM.mem (WordNode.dualWord (stackWord (st.wlpPs d)) ++ intervalWord Kt (st.wlpInterval d))
        (fun l => (st.wlpPetal d).R (l.drop (WordNode.dualWord (stackWord (st.wlpPs d))).length ++
          l.take (WordNode.dualWord (stackWord (st.wlpPs d))).length)) →
      NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
        (WordNode.dualWord (stackWord (st.wlpPs d)) ++ intervalWord Kt (st.wlpInterval d))
        (fun l => (st.wlpPetal d).R (l.drop (WordNode.dualWord (stackWord (st.wlpPs d))).length ++
          l.take (WordNode.dualWord (stackWord (st.wlpPs d))).length)) terms) :
    (∀ τ ∈ terms, OpenInv Kt letters decs PM (st.wlpUNext d Kt decs PM vac h τ) ∧
        (st.wlpUNext d Kt decs PM vac h τ).blacks.length = st.blacks.length) ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (terms.map fun τ => (st.wlpUNext d Kt decs PM vac h τ).value Kt m₁ m₂).sum := by
  obtain ⟨hst₁, val₁, base₁, blacks₁, cname₁, whites₁, hH₁, hU₁⟩ := h.wlpClear_spec laws hst
  set st₁ := st.wlpClear d with hst₁def
  set dsH := (st.wlpRecH d).1 with hdsH
  set ps := st.wlpPs d with hps
  set Th := (st.wlpParts d).2.2 with hTh
  set Tu := st.wlpTreeU d with hTu
  rw [OState.wlpDsH] at hH₁
  rw [← cname₁] at hH₁
  -- the cleared state on the map of `st`
  set s' := st₁.rebase st.base with hs'
  have e' : s' = st₁ := OState.rebase_eq base₁
  have hs₁ : OpenInv Kt letters decs PM s' := by rw [e']; exact hst₁
  have inv' := hs₁.inv
  -- the records of the hub and of `u` first
  set H : VRec D := ⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsH,
    .copy (CForest.ofList (stackOn ps (.leaf (st₁.cname (st.S.left⁻¹ (st.S.right d)))) :: Th))⟩ with hH
  set U : VRec D := ⟨d, [st.S.left d], Tu⟩ with hU
  have hHU : H ≠ U := fun e => by
    have := congrArg (fun v => st.C.shore v.root) e
    simp only [hH, hU] at this
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  have hH' : H ∈ s'.verts := hH₁
  have hAB₁ := listSplit_spec hH'
  set A₁ := (listSplit s'.verts H).1 with hA₁
  set B₁ := (listSplit s'.verts H).2 with hB₁
  have hU₁' : U ∈ A₁ ++ B₁ := by
    have hu : U ∈ s'.verts := hU₁
    rw [hAB₁] at hu
    exact mem_of_mem_split hu hHU.symm
  have hAB₂ := listSplit_spec hU₁'
  set A₂ := (listSplit (A₁ ++ B₁) U).1 with hA₂
  set B₂ := (listSplit (A₁ ++ B₁) U).2 with hB₂
  have hvp : (H :: U :: (A₂ ++ B₂)).Perm s'.verts := by
    rw [hAB₁]
    have p₁ : (A₁ ++ H :: B₁).Perm (H :: (A₁ ++ B₁)) := List.perm_middle
    have p₂ : (A₁ ++ B₁).Perm (U :: (A₂ ++ B₂)) := by
      rw [hAB₂]
      exact List.perm_middle
    exact (p₁.trans (p₂.cons H)).symm
  -- the black face `F`, listed from `right d`
  have hcol : s'.C.faceColour (st.S.right d) = true := by
    show st.C.faceColour (st.S.right d) = true
    rw [st.C.colourAcrossEdge, h.white]
    rfl
  obtain ⟨hL₀, hrd⟩ : st.wlpL₀ d ∈ s'.blacks ∧ st.S.right d ∈ st.wlpL₀ d := by
    obtain ⟨L, h₁, h₂⟩ := inv'.mem_blacks_of_colour hcol
    exact Classical.epsilon_spec (p := fun L : List D => L ∈ (st.wlpBase d).blacks ∧ st.S.right d ∈ L) ⟨L, h₁, h₂⟩
  set L₀ := st.wlpL₀ d with hL₀def
  set rot : List D → ℕ := turnTo (st.S.right d) with hrot
  set Fx := (L₀.rotate (rot L₀)).tail with hFxdef
  have hFx : L₀.rotate (rot L₀) = st.S.right d :: Fx := by
    obtain ⟨Fx', hFx'⟩ := rotate_turnTo hrd
    rw [hFxdef, hFx']
    rfl
  have cycF : IsCycleList (facePerm st.S) (st.S.right d :: Fx) := by
    rw [← hFx]
    exact (inv'.records.blackCycle L₀ hL₀).1.rotate _
  have hφ : facePerm st.S (st.S.right d) = st.S.left d := by
    show st.S.left (st.S.right (st.S.right d)) = st.S.left d
    rw [st.C.pairInvolutive]
  have hne : st.S.left d ≠ st.S.right d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set Fr := Fx.tail with hFrdef
  have hFr : Fx = st.S.left d :: Fr := by
    obtain ⟨Fr', hFr'⟩ := cycF.cons_next (by rw [hφ]; exact hne)
    rw [hφ] at hFr'
    rw [hFrdef, hFr']
    rfl
  have hmF : (st.S.right d :: st.S.left d :: Fr) ∈ s'.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hL₀
    rw [show L₀.rotate (rot L₀) = st.S.right d :: Fx from hFx, hFr] at this
    exact this
  have hAB₃ := listSplit_spec hmF
  set A₃ := (listSplit (s'.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).1 with hA₃
  set B₃ := (listSplit (s'.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).2 with hB₃
  set restB := A₃ ++ B₃ with hrestB
  have hbp : ((st.S.right d :: st.S.left d :: Fr) :: restB).Perm (s'.blacks.map fun L => L.rotate (rot L)) := by
    rw [hAB₃]
    exact List.perm_middle.symm
  -- the petal, listed from `right (left d)`
  obtain ⟨hw₁, hds₀⟩ : st.wlpW₁ d ∈ s'.whites ∧
      ((st.wlpW₁ d).ds = [d, st.S.right (st.S.left d)] ∨ (st.wlpW₁ d).ds = [st.S.right (st.S.left d), d]) := by
    obtain ⟨w₀, hw₀, hds₀, -⟩ := h.petal hst.inv
    have hm : w₀.ds ∈ s'.whites.map (·.ds) := by
      show w₀.ds ∈ st₁.whites.map (·.ds)
      rw [whites₁]
      exact List.mem_map_of_mem hw₀
    obtain ⟨w₁, hw₁, e⟩ := List.mem_map.mp hm
    exact Classical.epsilon_spec (p := fun w : WRec D => w ∈ (st.wlpBase d).whites ∧
      (w.ds = [d, st.S.right (st.S.left d)] ∨ w.ds = [st.S.right (st.S.left d), d])) ⟨w₁, hw₁, e ▸ hds₀⟩
  set w₁ := st.wlpW₁ d with hw₁def
  have hr₂d : st.S.right (st.S.left d) ≠ d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set kw : WRec D → ℕ := fun w => turnTo (st.S.right (st.S.left d)) w.ds with hkw
  set petalW := w₁.rotate s'.deco (kw w₁) with hpetalW
  have hpds : petalW.ds = [st.S.right (st.S.left d), d] := by
    show w₁.ds.drop (kw w₁) ++ w₁.ds.take (kw w₁) = [st.S.right (st.S.left d), d]
    rcases hds₀ with e | e
    · have hk : kw w₁ = 1 := by
        show turnTo (st.S.right (st.S.left d)) w₁.ds = 1
        rw [e]
        unfold turnTo
        rw [ite_eq_left (by simp), List.idxOf_cons_ne _ hr₂d.symm, List.idxOf_cons_self]
      rw [hk, e]
      rfl
    · have hk : kw w₁ = 0 := by
        show turnTo (st.S.right (st.S.left d)) w₁.ds = 0
        rw [e]
        unfold turnTo
        rw [ite_eq_left (by simp), List.idxOf_cons_self]
      rw [hk, e]
      rfl
  have hpm : petalW ∈ s'.whites.map fun w => w.rotate s'.deco (kw w) := List.mem_map_of_mem hw₁
  have hAB₄ := listSplit_spec hpm
  set A₄ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) petalW).1 with hA₄
  set B₄ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) petalW).2 with hB₄
  set restW := A₄ ++ B₄ with hrestW
  have hwp : (petalW :: restW).Perm (s'.whites.map fun w => w.rotate s'.deco (kw w)) := by
    rw [hAB₄]
    exact List.perm_middle.symm
  -- the normal form
  set c := s'.withRecords (H :: U :: (A₂ ++ B₂)) ((st.S.right d :: st.S.left d :: Fr) :: restB)
    (petalW :: restW) with hc
  have invc : StateInv Kt letters decs PM c := inv'.withRecords hvp rot hbp kw hwp
  have hstc : OpenInv Kt letters decs PM c :=
    ⟨invc, hs₁.marks.withRecords _ _ _, hs₁.roots.withRecords _ _ _, hs₁.supply⟩
  have valc : ∀ m₁ m₂, c.value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [OState.value_withRecords _ Kt hvp rot hbp kw hwp m₁ m₂, e', val₁]
  have blc : c.blacks.length = st.blacks.length := by
    have hl := hbp.length_eq
    rw [List.length_map] at hl
    show ((st.S.right d :: st.S.left d :: Fr) :: restB).length = _
    rw [hl, ← blacks₁, e']
  -- the new names of the interval
  obtain ⟨hy'nd, hy'fr, hy'lt⟩ : ([] ++ st.wlpY' d Kt).Nodup ∧ (∀ x ∈ c.legs, x ∉ st.wlpY' d Kt) ∧
      (st.wlpY' d Kt).map c.ltr = intervalWord Kt (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) ::
        c.fringes (c.S.left d)) := by
    obtain ⟨y', h₁, h₂, h₃⟩ := hstc.supply.allocate c.legs
      (intervalWord Kt (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) :: c.fringes (c.S.left d))) [] List.nodup_nil
    exact Classical.epsilon_spec (p := fun y' : List ℕ => ([] ++ y').Nodup ∧ (∀ x ∈ (st.wlpNorm d).legs, x ∉ y') ∧
      y'.map (st.wlpNorm d).ltr = intervalWord Kt (st.wlpInterval d)) ⟨y', h₁, h₂, h₃⟩
  set y' := st.wlpY' d Kt with hy'def
  set k₀ := (intervalLegs (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) :: c.fringes (c.S.left d))).length with hk₀
  -- the data of the move, the petal read through itself
  set pl₀ : LeafPlan D := ⟨d, dsH, ps, Th, Tu, A₂ ++ B₂, Fr, restB, petalW.R, restW, [], [], y',
    fun z _ => petalW.R (z.drop (z.length - k₀) ++ z.take (z.length - k₀)), 1, [], fun _ => 1, fun _ _ => 1⟩
    with hpl₀
  have dat₀ : LeafData Kt decs c pl₀ := {
    verts := rfl
    blacks := rfl
    whites := by
      show petalW :: restW = _
      rw [show petalW = ⟨petalW.ds, petalW.R⟩ from rfl, hpds]
      rfl
    dec := .inl ⟨rfl, rfl, fun _ _ => rfl⟩
    petal_eq := fun l => by
      show petalW.R l = petalW.R ((l.drop k₀ ++ l.take k₀).drop ((l.drop k₀ ++ l.take k₀).length - k₀) ++
        (l.drop k₀ ++ l.take k₀).take ((l.drop k₀ ++ l.take k₀).length - k₀)) * 1
      rw [mul_one, drop_take_rotate_back]
    nodup := by
      show (y' ++ []).Nodup
      simpa using hy'nd
    fresh := fun m hm hl => hy'fr m hl (by
      have hm' : m ∈ y' ++ [] := hm
      simpa using hm')
    letters_y := hy'lt }
  have movec : LeafAt c.S c.OuterP c.markedP pl₀.d := dat₀.leafAt invc h.move.1 h.move.2.2.1
  -- the map of the petal from the cut before the stack, in its normal form
  have hw₀c : (⟨[c.lpR₂ pl₀, pl₀.d], petalW.R⟩ : WRec D) ∈ c.whites := by
    rw [dat₀.whites]
    exact List.mem_cons_self
  have hR₁ := invc.region_mem _ hw₀c
  change PM.mem (c.legWord (itemLegs (c.deco.reading [c.lpR₂ pl₀, pl₀.d]))) petalW.R at hR₁
  rw [dat₀.petal_word invc] at hR₁
  have hR' := PM.rot hR₁
  obtain ⟨hsum, hterms⟩ := hT hR'
  have hlen := dat₀.intervalWord_length invc
  have hsplit := OState.value_split_disk invc hw₀c
    (terms.map fun τ l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀)) fun y hy => by
      rw [dat₀.petal_word invc] at hy
      obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := valid_append_iff.mp hy
      have hl₁ : y₁.length = k₀ := by
        rw [← hy₁.length_eq, hlen]
        rfl
      have hl₂ : y₂.length = (WordNode.dualWord (stackWord pl₀.ps)).length := hy₂.length_eq.symm
      have e₂ := hsum (y₂ ++ y₁) (valid_append_iff.mpr ⟨y₂, y₁, rfl, hy₂, hy₁⟩)
      beta_reduce at e₂
      rw [List.drop_left' hl₂, List.take_left' hl₂] at e₂
      refine Eq.trans (e₂ : petalW.R (y₁ ++ y₂) = _) ?_
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun τ _ => ?_
      simp only [Function.comp_apply, List.drop_left' hl₁, List.take_left' hl₁]
  -- the move for each term
  have key : ∀ τ ∈ terms, OpenInv Kt letters decs PM (st.wlpUNext d Kt decs PM vac h τ) ∧
      (st.wlpUNext d Kt decs PM vac h τ).blacks.length = st.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [c.lpR₂ pl₀, pl₀.d] (fun l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀))).value
        Kt m₁ m₂ = (st.wlpUNext d Kt decs PM vac h τ).value Kt m₁ m₂ := by
    intro τ hτ
    obtain ⟨hB, hA, hgen, hnat⟩ := hterms τ hτ
    have e : st.wlpUNext d Kt decs PM vac h τ = c.lpTermNext Kt decs PM vac pl₀ τ movec := by
      unfold OState.wlpUNext
      exact dite_cond_eq_true (eq_true movec)
    obtain ⟨h₁, h₂, h₃⟩ := dat₀.lpTermNext_spec laws wl hstc rfl movec hB hA hgen hnat
    rw [e]
    exact ⟨h₁, h₂.trans blc, h₃⟩
  refine ⟨fun τ hτ => ⟨(key τ hτ).1, (key τ hτ).2.1⟩, fun m₁ m₂ => ?_⟩
  have e₁ := hsplit m₁ m₂
  rw [List.map_map] at e₁
  rw [← valc m₁ m₂, e₁]
  congr 1
  exact List.map_congr_left fun τ hτ => (key τ hτ).2.2 m₁ m₂

/-- **The unshaded doubled leaf with its next states** (Lemma 14.11): the states `WLPAt.nextStates` have the
invariant and as many black faces, and their values sum to the value. -/
theorem WLPAt.nextStates_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d) :
    (∀ s ∈ h.nextStates Kt decs PM bank vac GenMap, OpenInv Kt letters decs PM s) ∧
      (∀ s ∈ h.nextStates Kt decs PM bank vac GenMap, s.blacks.length = st.blacks.length) ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((h.nextStates Kt decs PM bank vac GenMap).map fun s => s.value Kt m₁ m₂).sum := by
  obtain ⟨h₁, h₂⟩ := h.terms_spec laws wl hst (st.wlpTerms d Kt bank vac GenMap) fun hR => nfTerms_spec wl.nf hR
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ => ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hs
    exact (h₁ τ hτ).1
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hs
    exact (h₁ τ hτ).2
  · rw [h₂ m₁ m₂, WLPAt.nextStates, List.map_map]
    rfl

/-- **The white leaf petal at `d` as transitions**: the states after the moves of the terms of
the petal, on the darts of the cut of the leaf, with the invariant and as many black faces, whose values sum to the
value. -/
theorem WLPAt.transition (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  obtain ⟨h₁, h₂, h₃⟩ := h.nextStates_spec laws wl hst
  have hcard : Fintype.card (h.move.cut st.C).Dart < Fintype.card D := by
    have := (h.move.cut st.C).card
    omega
  exact ⟨(h.move.cut st.C).Dart, (h.move.cut st.C).fintype, (h.move.cut st.C).decEq,
    h.nextStates Kt decs PM bank vac GenMap, 0, hcard, h₁, fun s hs => by rw [Nat.add_zero]; exact h₂ s hs,
    fun m₁ m₂ => by rw [pow_zero, one_mul]; exact h₃ m₁ m₂⟩

end Step2

/-- **The white leaf petal is a transition of the open induction**: at a white leaf petal the moves of the terms of the petal give states with the invariant on fewer
darts, as many black faces, whose values sum to the value. -/
theorem wlpTransitions {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
    (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap) :
    WLPTransitions Kt letters decs PM := by
  intro D _ _ st hst d move
  exact WLPAt.transition laws wl hst ⟨move.1, move.2⟩

end SymPlGH.Decision.Even.Open
