module

public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusCloseFold

/-!
# The pieces of the expansion with markers (Lemma 14.40, (R1))

The expansion with a marker on every leg (`Record.plusTagged`) is built from two kinds of pieces (`Blk`):

* the leaves that the expansion writes for itself and that carry no end of a run (`FlowLeaf`): identities, bends, and
  the crossings of the expansion (`GoodTable`): a colour letter passing the string of a port, `Y A → A Y`, with the
  port below the duals, or a single wire passing a string by its transport, `Y M → N Y`, `M` and `N` letters of the
  datum read forwards, both colour letters or neither;
* the local tensors with their legs (`Blk.occ`): the coupon between the words `u` and `v` of letters of the datum,
  with the marker of the leg `o` on every leg; the words are those that `Record.legWords` names for the local tensor.

`Record.plusTagged_blk`: at a covered record whose transports keep the colour letters, the expansion with markers is
built from these pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The pieces -/

/-- **A crossing of the expansion**: a colour letter passing the string of a port below the duals from its right, or
a letter `M` read forwards passing it by its transport to the letter `N` read forwards, `M` and `N` both colour letters
or neither. -/
def PlusCatalogue.GoodTable (s t : ℕ × Bool) : Prop :=
  s.2 = false ∧ t.2 = false ∧ ∃ q < Cat.n1 ws, ∃ b : Bool,
    (∃ sc cc : Bool, s.1 = Cat.catAddr ws q b sc cc true ∧ t.1 = Cat.catAddr ws q b sc cc false) ∨
    (∃ M N : Letter, M ∈ Cat.letters ∧ N ∈ Cat.letters ∧ M.2 = false ∧ N.2 = false ∧
      Cat.isColour N = Cat.isColour M ∧ s.1 = Cat.transAddr ws q b M true ∧ t.1 = Cat.transAddr ws q b N false)

/-- **A leaf without an end of a run**: an identity, a bend, a crossing of the expansion, or the reader of the
current at the output of a transport. -/
def PlusCatalogue.FlowLeaf : CExpr P.R.signature → Prop
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .table _ s t => Cat.GoodTable ws s t
  | .read _ => True
  | _ => False

/-- The identity leg on the letter `a`. -/
def PlusCatalogue.idLeg (_i _j _o : ℕ) (a : Letter) : CExpr P.R.signature := .identity (Cat.leafAddr ws a, false)

/-- **The pieces of the expansion with markers**, the local tensors with their words given by `Q` (node, local
tensor, source, target). -/
inductive Blk (Q : ℕ → ℕ → Word → Word → Prop) : CExpr P.R.signature → Prop
  | plain {c : CExpr P.R.signature} : Cat.FlowLeaf ws c → Blk Q c
  | occ {i j : ℕ} {k : Fin P.R.signature.coupons} {u v : Word} : Q i j u v → (∀ a ∈ u, a ∈ Cat.letters) →
      (∀ a ∈ v, a ∈ Cat.letters) → Blk Q (Cat.wrapOcc ws (Cat.legTag ws i j) k u v)
  | comp {f g : CExpr P.R.signature} : Blk Q f → Blk Q g → Blk Q (.comp f g)
  | tensor {f g : CExpr P.R.signature} : Blk Q f → Blk Q g → Blk Q (.tensor f g)

variable {Cat ws}

theorem Blk.mono {Q Q' : ℕ → ℕ → Word → Word → Prop} (hQ : ∀ i j u v, Q i j u v → Q' i j u v) :
    ∀ {c : CExpr P.R.signature}, Blk Cat ws Q c → Blk Cat ws Q' c
  | _, .plain h => .plain h
  | _, .occ h hu hv => .occ (hQ _ _ _ _ h) hu hv
  | _, .comp hf hg => .comp (Blk.mono hQ hf) (Blk.mono hQ hg)
  | _, .tensor hf hg => .tensor (Blk.mono hQ hf) (Blk.mono hQ hg)

/-! ## The pieces that the expansion writes for itself -/

/-- **An expression of leaves without ends.** -/
def AllFlow (Cat : PlusCatalogue P) (ws : WordProgram) : CExpr P.R.signature → Prop
  | .comp f g => AllFlow Cat ws f ∧ AllFlow Cat ws g
  | .tensor f g => AllFlow Cat ws f ∧ AllFlow Cat ws g
  | c => Cat.FlowLeaf ws c

theorem Blk.of_allFlow {Q : ℕ → ℕ → Word → Word → Prop} : ∀ {c : CExpr P.R.signature}, AllFlow Cat ws c → Blk Cat ws Q c
  | .comp _ _, h => .comp (Blk.of_allFlow h.1) (Blk.of_allFlow h.2)
  | .tensor _ _, h => .tensor (Blk.of_allFlow h.1) (Blk.of_allFlow h.2)
  | .occ _, h => .plain h
  | .read _, h => .plain h
  | .table _ _ _, h => .plain h
  | .identity _, h => .plain h
  | .cup _, h => .plain h
  | .cap _, h => .plain h
  | .select _, h => .plain h

theorem allFlow_idPorts : ∀ ps : List (ℕ × Bool), AllFlow Cat ws (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, allFlow_idPorts (q :: ps)⟩

theorem allFlow_cupPorts : ∀ ps : List (ℕ × Bool), AllFlow Cat ws (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, trivial, allFlow_cupPorts (q :: ps), trivial⟩

theorem allFlow_capPorts : ∀ ps : List (ℕ × Bool), AllFlow Cat ws (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨⟨allFlow_idPorts _, trivial, allFlow_idPorts _⟩, allFlow_capPorts (q :: ps)⟩

theorem allFlow_crossP (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) : AllFlow Cat ws (Cat.crossProgram ws s c p) :=
  ⟨rfl, rfl, p.1, hp, p.2, Or.inl ⟨s, c, rfl, rfl⟩⟩

theorem allFlow_crossPinv (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) :
    AllFlow Cat ws (Cat.crossPinv ws s c p) :=
  ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, allFlow_crossP s c (p := (p.1, !p.2)) hp, trivial⟩, trivial, trivial, trivial⟩

theorem allFlow_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, q.1 < Cat.n1 ws) → AllFlow Cat ws (Cat.crossLeftRev ws s c qs)
  | [], _ => trivial
  | q :: rest, h => ⟨⟨allFlow_idPorts _, allFlow_crossP s c (h q (List.mem_cons_self ..))⟩,
      allFlow_crossLeftRev s c rest (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), trivial⟩

theorem allFlow_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, q.1 < Cat.n1 ws) :
    AllFlow Cat ws (Cat.crossLeft ws s c ps) :=
  allFlow_crossLeftRev s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem allFlow_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, q.1 < Cat.n1 ws) → AllFlow Cat ws (Cat.crossRight ws s c ps)
  | [], _ => trivial
  | p :: rest, h => ⟨⟨allFlow_crossPinv s c (h p (List.mem_cons_self ..)), allFlow_idPorts _⟩, trivial,
      allFlow_crossRight s c rest (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

/-! ## The local tensors -/

theorem colourPair_listed (s : Bool) : ∀ a ∈ [Cat.colourLetter s true, Cat.colourLetter s false], a ∈ Cat.letters := by
  simp [Cat.colourLetter_mem]

theorem flatW_listed' (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

theorem blk_occAt {Q : ℕ → ℕ → Word → Word → Prop} (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word)
    (hQ : k.isSome → Q i j u v) (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    ∀ c, Cat.occAt ws (Cat.legTag ws) i j k u v = some c → Blk Cat ws Q c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact .occ (hQ rfl) hu hv

theorem blk_occSelAt {Q : ℕ → ℕ → Word → Word → Prop} (i j : ℕ) (k : Option (Fin P.R.signature.coupons))
    (u v : Word) (hQ : k.isSome → Q i j u v) (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    ∀ c, Cat.occSelAt ws (Cat.legTag ws) i j k u v = some c → Blk Cat ws Q c :=
  blk_occAt i j k u v hQ hu hv

/-! ## The trees -/

mutual
/-- The local tensors of a tree, their numbers between the counter and its end, increasing. -/
theorem localWords_spec (s : Bool) : ∀ (t : RTree) (j : ℕ),
    j ≤ (RTree.localWords Cat s t j).2 ∧ (∀ x ∈ (RTree.localWords Cat s t j).1, j ≤ x.1 ∧ x.1 < (RTree.localWords Cat s t j).2) ∧
      ((RTree.localWords Cat s t j).1.map Prod.fst).Pairwise (· < ·)
  | .equality cs, j => by
      simp only [RTree.localWords]
      exact forest_localWords_spec s cs j
  | .crossing _ _ _ c, j => by
      simp only [RTree.localWords]
      exact localWords_spec s c j
  | .readout _ k _ d, j => by
      simp only [RTree.localWords]
      refine ⟨by omega, ?_, by simp⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp only; omega
  | .corner _, j => by simp [RTree.localWords]

theorem forest_localWords_spec (s : Bool) : ∀ (f : RForest) (j : ℕ),
    j ≤ (RForest.localWords Cat s f j).2 ∧
      (∀ x ∈ (RForest.localWords Cat s f j).1, j ≤ x.1 ∧ x.1 < (RForest.localWords Cat s f j).2) ∧
      ((RForest.localWords Cat s f j).1.map Prod.fst).Pairwise (· < ·)
  | .nil, j => by simp [RForest.localWords]
  | .cons t .nil, j => by
      simp only [RForest.localWords]
      exact localWords_spec s t j
  | .cons t (.cons t' rest), j => by
      simp only [RForest.localWords]
      obtain ⟨h1, h2, h3⟩ := localWords_spec s t (j + 1)
      obtain ⟨h4, h5, h6⟩ := forest_localWords_spec s (.cons t' rest) (RTree.localWords Cat s t (j + 1)).2
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only; omega
        · rcases List.mem_append.mp hx with hx | hx
          · have := h2 x hx; omega
          · have := h5 x hx; omega
      · simp only [List.map_cons, List.map_append, List.pairwise_cons, List.mem_append, List.mem_map]
        refine ⟨?_, List.pairwise_append.mpr ⟨h3, h6, ?_⟩⟩
        · rintro a (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · have := h2 x hx; omega
          · have := h5 x hx; omega
        · intro a ha b hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          have := h2 x hx; have := h5 y hy; omega
end

theorem find?_key {α : Type} : ∀ (L : List (ℕ × α)), (L.map Prod.fst).Pairwise (· < ·) → ∀ x ∈ L,
    L.find? (fun e => decide (e.1 = x.1)) = some x
  | [], _, x, hx => by simp at hx
  | y :: L, hp, x, hx => by
      simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hp
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have hlt : y.1 < x.1 := hp.1 _ ⟨x, hx, rfl⟩
        rw [List.find?_cons_of_neg (by simp; omega)]
        exact find?_key L hp.2 x hx

theorem blk_readoutMap (leg_i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p → ∀ c, Cat.readoutMap ws (Cat.legTag ws) leg_i s k d p j = some c →
      Blk Cat ws (fun i' jj u v => i' = leg_i ∧ jj = j ∧ u = [Cat.colourLetter s false] ∧
        v = Cat.wl (Cat.readoutWire s k)) c
  | 0, _, j, _, c, h => blk_occSelAt leg_i j _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (by simp [Cat.colourLetter_mem]) (Cat.wl_listed _) c h
  | d + 1, p, j, hc, c, h => by
      obtain ⟨x, z, hxz, hx, _, hz⟩ := hc
      simp only [PlusCatalogue.readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨inner, hin, rfl⟩ := h
      have lx : (Cat.flatAddr ws x, false).1 < Cat.n1 ws := PlusCatalogue.low_flatAddr x hx false
      exact .comp (.tensor (.plain trivial) (.plain trivial))
        (.comp (.tensor (Blk.of_allFlow (allFlow_crossRight s false [(Cat.flatAddr ws x, true)]
          (by simp only [List.mem_singleton]; rintro q rfl; exact lx))) (.plain trivial))
          (.tensor (.plain trivial) (.tensor (blk_readoutMap leg_i s k d z j hz inner hin) (.plain trivial))))

/-- The local tensors of a tree, named by their numbers. -/
def treeQ (i : ℕ) (L : List (ℕ × Word × Word)) : ℕ → ℕ → Word → Word → Prop :=
  fun i' jj u v => i' = i ∧ (jj, u, v) ∈ L

mutual
theorem blk_treeMap (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
    ∀ c : CExpr P.R.signature × ℕ, Cat.treeMap ws (Cat.legTag ws) i s t j = some c →
      Blk Cat ws (treeQ i (RTree.localWords Cat s t j).1) c.1 ∧ c.2 = (RTree.localWords Cat s t j).2
  | .equality cs, j, hc, c, h => by
      simp only [PlusCatalogue.treeMap] at h
      simp only [RTree.localWords]
      exact blk_forestMap i s cs j (by simpa [PlusCatalogue.TreeCovered] using hc) c h
  | .crossing _ p inv ch, j, hc, c, h => by
      simp only [PlusCatalogue.TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      obtain ⟨hg, h2⟩ := blk_treeMap i s ch j hch cj hcj
      simp only [RTree.localWords]
      have ly : (Cat.flatAddr ws p, false).1 < Cat.n1 ws := PlusCatalogue.low_flatAddr p hp false
      have hY : ∀ q ∈ [(Cat.flatAddr ws p, false)], q.1 < Cat.n1 ws := by
        simp only [List.mem_singleton]; rintro q rfl; exact ly
      refine ⟨?_, h2⟩
      cases inv
      · exact .comp (.tensor (.plain trivial) (.plain trivial))
          (.comp (.tensor (Blk.of_allFlow (allFlow_crossRight s false [(Cat.flatAddr ws p, true)]
            (by simp only [List.mem_singleton]; rintro q rfl; exact ly))) (.plain trivial))
            (.tensor (.plain trivial) (.tensor hg (.plain trivial))))
      · exact .comp (.tensor (.plain trivial) (.plain trivial))
          (.comp (.tensor (Blk.of_allFlow (allFlow_crossRight _ _ _ hY)) (.plain trivial))
            (.tensor (.plain trivial) (.tensor hg (.plain trivial))))
  | .readout _ k p d, j, hc, c, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      simp only [PlusCatalogue.TreeCovered] at hc
      refine ⟨Blk.mono ?_ (blk_readoutMap i s k d p j hc.2 e he), by simp [RTree.localWords]⟩
      rintro i' jj u v ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, by simp [RTree.localWords]⟩
  | .corner _, j, hc, c, h => by simp [PlusCatalogue.TreeCovered] at hc

theorem blk_forestMap (i : ℕ) (s : Bool) : ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
    ∀ c : CExpr P.R.signature × ℕ, Cat.forestMap ws (Cat.legTag ws) i s f j = some c →
      Blk Cat ws (treeQ i (RForest.localWords Cat s f j).1) c.1 ∧ c.2 = (RForest.localWords Cat s f j).2
  | .nil, j, hc, c, h => by simp [PlusCatalogue.ForestCovered] at hc
  | .cons t .nil, j, hc, c, h => by
      simp only [PlusCatalogue.forestMap] at h
      simp only [RForest.localWords]
      exact blk_treeMap i s t j (by simpa [PlusCatalogue.ForestCovered] using hc) c h
  | .cons t (.cons t' rest), j, hc, c, h => by
      simp only [PlusCatalogue.ForestCovered] at hc
      obtain ⟨_, ht, hr⟩ := hc
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      obtain ⟨b1, e1⟩ := blk_treeMap i s t (j + 1) ht tj htj
      rw [e1] at hrj
      obtain ⟨b2, e2⟩ := blk_forestMap i s (.cons t' rest) _ hr rj hrj
      simp only [RForest.localWords]
      refine ⟨.comp (blk_occAt i j _ _ _ (fun _ => ⟨rfl, List.mem_cons_self ..⟩) (by simp [Cat.colourLetter_mem])
        (by simp [Cat.colourLetter_mem]) dup hdup) (.tensor (Blk.mono ?_ b2) (Blk.mono ?_ b1)), e2⟩
      · rintro i' jj u v ⟨rfl, hm⟩
        exact ⟨rfl, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩
      · rintro i' jj u v ⟨rfl, hm⟩
        exact ⟨rfl, List.mem_cons_of_mem _ (List.mem_append_left _ hm)⟩
end

/-! ## The nodes of the expressions -/

variable (K : RecordKit)

/-- **The local tensors of a record**, with the words that `Record.legWords` names. -/
def recQ (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) : ℕ → ℕ → Word → Word → Prop := fun i j u v => Record.legWords Cat K r i j = some (u, v)

/-- **The transports keep the colour letters**: the transport of a current of a bank past a string is a colour letter
exactly when the current is. -/
def PlusCatalogue.TransColour (Cat : PlusCatalogue P) : Prop :=
  ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.isColour (Cat.trW Y M, false) = Cat.isColour (M, false)

variable {K}

/-- **A transport past a port of the program** is a piece: its table is a transport of a current of a bank. -/
theorem blk_transB (htr : Cat.TransColour) (hcl : Cat.BankClosed) {Q : ℕ → ℕ → Word → Word → Prop}
    {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M : ℕ} (hM : Cat.bank M) : Blk Cat ws Q (Cat.transB ws a M) := by
  have hMl := (hcl [] M hM).2
  have hNl := (hcl [] _ (hcl (portWordAt (Cat.plusProgram ws) a) M hM).1).2
  exact .comp (.plain ⟨rfl, rfl, a.1, ha, a.2, Or.inr ⟨_, _, hMl, hNl, rfl, rfl, htr _ _ hM, rfl, rfl⟩⟩)
    (.tensor (.plain trivial) (.plain trivial))

/-- **A transport past a list of ports of the program** is a piece. -/
theorem blk_transF (htr : Cat.TransColour) (hcl : Cat.BankClosed) {Q : ℕ → ℕ → Word → Word → Prop} :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ a ∈ D, a.1 < Cat.n1 ws) → Cat.bank M → Blk Cat ws Q (Cat.transF ws D M)
  | [], _, _, _ => .plain trivial
  | [a], M, hD, hM => blk_transB htr hcl (hD a (by simp)) hM
  | a :: b :: L, M, hD, hM =>
      .comp (.tensor (.plain trivial) (blk_transF htr hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM))
        (.tensor (blk_transB htr hcl (hD a (by simp)) (PlusCatalogue.bank_trF (ws := ws) Cat hcl _ M hM)) (Blk.of_allFlow (allFlow_idPorts _)))

theorem dualPorts_lt {D : List (ℕ × Bool)} {n : ℕ} (hD : ∀ a ∈ D, a.1 < n) : ∀ a ∈ dualPorts D, a.1 < n := by
  intro a ha
  simp only [dualPorts, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hD b hb

/-- **A side of a rotation on ports of the program** is a piece when its given expression is. -/
theorem blk_sideE (htr : Cat.TransColour) (hcl : Cat.BankClosed) {Q : ℕ → ℕ → Word → Word → Prop}
    (D : List (ℕ × Bool)) (ok : Bool) (hD : ok = true → ∀ a ∈ D, a.1 < Cat.n1 ws) (wires tgtWires : List Item)
    {x : CExpr P.R.signature} (h : Blk Cat ws Q x) :
    Blk Cat ws Q (Cat.sideE ws D ok wires tgtWires x) := by
  unfold PlusCatalogue.sideE PlusCatalogue.sideCore
  cases ok
  · exact h
  · have hD' := hD rfl
    simp only [ite_true]
    split
    · exact Blk.of_allFlow (allFlow_idPorts _)
    · split
      · split_ifs with hc
        · exact .comp (.tensor (.plain trivial) (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.plain trivial)))
            (.comp (.tensor (.plain trivial) (.tensor (blk_transF htr hcl D _ hD' hc.2.1) (.plain trivial)))
              (.tensor (.plain trivial) (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.plain trivial))))
        · exact h
      · split_ifs with hc
        · exact .comp (.tensor (Blk.of_allFlow (allFlow_cupPorts _)) (.tensor (.plain trivial)
              (Blk.of_allFlow (allFlow_idPorts _))))
            (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor
                (blk_transF htr hcl _ _ (dualPorts_lt hD') hc.1) (Blk.of_allFlow (allFlow_idPorts _))))
              (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor (.plain trivial)
                (Blk.of_allFlow (allFlow_capPorts _)))))
        · exact h
      · exact h
    · exact h

/-- **The ports of items that are nodes of the program** lie in the program of the expansion. -/
theorem ports_lt_of_nodes {l : List Item} (h : l.all (itemIsNode ws) = true) :
    ∀ p ∈ Cat.ports ws l, p.1 < Cat.n1 ws := by
  intro p hp
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  have hn := List.all_eq_true.mp h it hit
  cases it with
  | node i b =>
      simp only [itemIsNode, decide_eq_true_eq] at hn
      simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hp
      subst hp
      have := Cat.flatAddr_lt ws i hn
      unfold PlusCatalogue.n1 PlusCatalogue.n0
      simp only; omega
  | wire a => simp [itemIsNode] at hn

theorem blk_nodePlus (htr : Cat.TransColour) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (henv : ∀ j c, env j = some c → Blk Cat r.program (recQ Cat K r) c)
    (i : ℕ) (e : ENode) (hei : r.exprs.getD i (.cup 0) = e) (hcov : Cat.NodeCovered r.program K e) :
    ∀ c, Cat.nodePlus r.program (Cat.legTag r.program) K legs env i e = some c → Blk Cat r.program (recQ Cat K r) c := by
  intro c h
  cases e with
  | fixed t s g =>
      refine blk_occSelAt i 0 _ _ _ (fun hk => ?_) (flatW_listed' _) (flatW_listed' _) c h
      unfold recQ Record.legWords
      rw [hei]
      simp [hk]
  | fixedMap t s g =>
      refine blk_occSelAt i 0 _ _ _ (fun hk => ?_) (flatW_listed' _) (flatW_listed' _) c h
      unfold recQ Record.legWords
      rw [hei]
      simp [hk]
  | cup p => cases h; exact .plain trivial
  | ident p => cases h; exact .plain trivial
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      have hD : (cJ.1.all (itemIsNode r.program)) = true →
          ∀ a ∈ dualPorts (Cat.ports r.program cJ.1), a.1 < Cat.n1 r.program :=
        fun hok => dualPorts_lt (ports_lt_of_nodes hok)
      have hcl : Cat.BankClosed := hcov.1
      exact .comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (Blk.of_allFlow (allFlow_cupPorts _)))
        (.comp (.tensor (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _))
              (blk_sideE htr hcl _ _ hD _ _ (henv _ _ hxL)))
            (.tensor (blk_sideE htr hcl _ _ hD _ _ (henv _ _ hxR)) (Blk.of_allFlow (allFlow_idPorts _))))
            (Blk.of_allFlow (allFlow_idPorts _)))
          (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor (henv _ _ hxJ) (Blk.of_allFlow (allFlow_idPorts _))))
            (.tensor (Blk.of_allFlow (allFlow_capPorts _)) (Blk.of_allFlow (allFlow_idPorts _)))))
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .tensor (henv _ _ hx) (henv _ _ hy)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .tensor (henv _ _ hx) (henv _ _ hy)
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .comp (henv _ _ hx) (henv _ _ hy)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .comp (henv _ _ hx) (henv _ _ hy)
  | scalar c' a => exact henv _ _ h
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (henv _ _ hx) (.tensor (Blk.of_allFlow (allFlow_idPorts _))
        (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_idPorts _))))
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (Blk.of_allFlow (allFlow_cupPorts _))
        (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor (henv _ _ hx) (Blk.of_allFlow (allFlow_idPorts _))))
          (.tensor (Blk.of_allFlow (allFlow_capPorts _)) (Blk.of_allFlow (allFlow_idPorts _))))
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := h
      exact .comp (henv _ _ hx) (.tensor (Blk.of_allFlow (allFlow_idPorts _))
        (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_idPorts _))))
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (.tensor (Blk.of_allFlow (allFlow_cupPorts _)) (Blk.of_allFlow (allFlow_idPorts _)))
        (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (henv _ _ hx))
  | transport p w inv =>
      have hp : p < r.program.length := hcov.1
      have hfp1 : Cat.flatAddr r.program p < Cat.n1 r.program := PlusCatalogue.low_flatAddr p hp false
      rcases hcov.2 with ⟨M', nn, hm', hbank, hshape, hnn⟩ |
          ⟨N', nn, hinv, hincl, hm', hbank, hround, -, -, hnn⟩
      · have hM : (M', false) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        have hN : ∀ x, Cat.wl nn = [x] → x ∈ Cat.letters := fun x hx => Cat.wl_listed nn _ (by rw [hx]; simp)
        simp only [PlusCatalogue.nodePlus, hm', if_pos hbank] at h
        cases inv
        · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h hnn
          subst h
          exact .comp (.plain ⟨rfl, rfl, _, hfp1, false, Or.inr ⟨_, _, hM, hN _ hnn, rfl, rfl, htr _ _ hbank, rfl, rfl⟩⟩)
            (.tensor (.plain trivial) (.plain trivial))
        · simp only [ite_true, Option.some.injEq] at h hnn
          subst h
          refine .comp (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial)))
            (.comp (.tensor (.plain trivial) (.tensor (.comp (.plain ⟨rfl, rfl, _, hfp1, true, Or.inr ⟨_, _, hM,
              hN _ hnn, rfl, rfl, htr _ _ hbank, rfl, rfl⟩⟩) (.tensor (.plain trivial) (.plain trivial)))
              (.plain trivial)))
              (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial))))
      · subst hinv
        have hNt : (N', true) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        have hNf : (N', false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        have hMt : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N', true) ∈ Cat.letters :=
          Cat.wl_listed nn _ (by rw [hnn]; simp)
        have hMf : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N', false) ∈ Cat.letters := by
          simpa using Cat.letters_dual _ hMt
        have hcol := htr (Cat.flatW (r.program.word p)) _ hbank
        rw [hround] at hcol
        simp only [PlusCatalogue.nodePlus, hm'] at h
        rw [if_pos ⟨trivial, hincl, hbank, hround⟩, Option.some.injEq] at h
        subst h
        exact .comp (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial)))
          (.comp (.tensor (.plain trivial) (.tensor (.comp (.plain ⟨rfl, rfl, _, hfp1, false, Or.inr ⟨_, _, hMf,
            hNf, rfl, rfl, hcol, rfl, rfl⟩⟩) (.tensor (.plain trivial) (.plain trivial)))
            (.plain trivial)))
            (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial))))
  | detached t w =>
      obtain ⟨m, hm, _, _, _, htc⟩ := hcov
      simp only [PlusCatalogue.nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := h
        rename_i m' hm'
        have hmm : m' = m := by rw [hm] at hm'; exact (List.singleton_inj.mp hm').symm
        subst hmm
        have hY : ∀ q ∈ Cat.ports r.program (dualItems l), q.1 < Cat.n1 r.program := by
          refine PlusCatalogue.low_ports (Cat := Cat) (dualItems l) fun it hit => ?_
          have hl' := PlusCatalogue.items_inProgram _ t htc l hl
          simp only [dualItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨it', h', rfl⟩ := hit
          cases it' with
          | node i b =>
              have := hl' _ h'
              simpa [Item.dual, Item.InProgram] using this
          | wire a => simp [Item.dual, Item.InProgram]
        obtain ⟨btm, etm⟩ := blk_treeMap i _ t 2 htc tm htm
        obtain ⟨hs1, hs2, hs3⟩ := localWords_spec (Cat := Cat) (Cat.side m') t 2
        have hQt : ∀ i' jj u v, treeQ i (RTree.localWords Cat (Cat.side m') t 2).1 i' jj u v →
            recQ Cat K r i' jj u v := by
          rintro i' jj u v ⟨rfl, hmem⟩
          have hb := hs2 _ hmem
          simp only at hb
          unfold recQ Record.legWords; rw [hei]; simp only [hm]
          rw [if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), find?_key _ hs3 _ hmem]
          rfl
        have bi := blk_occAt (Q := recQ Cat K r) i 0 _ _ _ (fun _ => by unfold recQ Record.legWords; rw [hei]; simp [hm])
          (Cat.wl_listed m') (colourPair_listed _) incl hincl
        have bo := blk_occAt (Q := recQ Cat K r) i 1 _ _ _ (fun _ => by unfold recQ Record.legWords; rw [hei]; simp [hm])
          (by simp) (by simp [Cat.colourLetter_mem]) one hone
        have bt := blk_occAt (Q := recQ Cat K r) i tm.2 _ _ _ (fun _ => by
            unfold recQ Record.legWords; rw [hei]; simp only [hm]
            rw [if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), if_pos etm])
          (colourPair_listed _) (by simp) two htwo
        exact .comp bi (.comp (.tensor (.plain trivial) (.tensor (.comp bo (Blk.mono hQt btm)) (.plain trivial)))
          (.comp (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_crossLeft _ _ _ hY)))
            (.tensor bt (Blk.of_allFlow (allFlow_idPorts _)))))
      · cases h

theorem blk_plusFrom (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K)
    (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), acc.length = i → es = r.exprs.drop i →
      (∀ c ∈ acc, ∀ x, c = some x → Blk Cat r.program (recQ Cat K r) x) →
        ∀ c ∈ Cat.plusFrom r.program (Cat.legTag r.program) K legs i acc es, ∀ x, c = some x →
          Blk Cat r.program (recQ Cat K r) x
  | _, acc, [], _, _, hacc => hacc
  | i, acc, e :: rest, hlen, hes, hacc => by
      simp only [PlusCatalogue.plusFrom]
      have hi : i < r.exprs.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hes
        cases hes
      have hei : r.exprs.getD i (.cup 0) = e := by
        rw [List.getD_eq_getElem _ _ hi]
        rw [List.drop_eq_getElem_cons hi] at hes
        exact (List.cons.inj hes).1.symm
      have hrest : rest = r.exprs.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi] at hes
        exact (List.cons.inj hes).2
      have hmem : e ∈ r.exprs := by rw [← hei, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      refine blk_plusFrom htr r hcov legs (i + 1) _ rest (by simp [hlen]) hrest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine blk_nodePlus htr r legs _ ?_ i e hei (hcov e hmem) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

/-- **The expansion with markers is built from the pieces**: identities, bends, the crossings of the expansion, and the
local tensors with their legs, each with the words that `Record.legWords` names. -/
theorem Record.plusTagged_blk (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) :
    Blk Cat r.program (recQ Cat K r) (Record.plusTagged Cat K r).2 := by
  simp only [Record.plusTagged, Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
      r.rootNode none with
  | none => exact .plain trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := blk_plusFrom htr r hcov (r.exprLegs K) 0 [] r.exprs rfl rfl (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode
          (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

end SymPlGH.Paper.Section14Record
