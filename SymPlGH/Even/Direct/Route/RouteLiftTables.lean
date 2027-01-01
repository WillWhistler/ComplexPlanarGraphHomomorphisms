module

public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Even.Direct.Route.RouteFarWords

/-!
# The tables of the network at the lifts at the expression of a route entry

Section 14 (the compilation reads the words only at the ports
of the expression), Lemma 14.37, read in the labelled frame of Section 13.

The clause and the output of a table at the lifts read only the words of its ports (`liftTabC_movedPorts`,
`liftTabF_movedPorts`), so they agree at ports moved to ports carrying the same words. Two expansions differing only in
their tables expand an expression alike when the tables agree at the words of its table nodes
(`expandVars_congr_tables`); the table nodes of the compiled expression of the decorated replay are the coupons of
list `1` of its owners at the addresses of their words (`tablesAll_compressReplayC_owners`). So the network at the
lifts, the kept entries of the table off COPY, expands the expression of a route entry as the route does when every
table node of the compiled expression reads a kept entry off COPY (`RouteIslandC.expandVars_liftX_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace LiftedLetters

open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Word portWordAt OExpr Letter dualLetter
  datumExpansionAt)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (X : CompressedExpansion R₀.signature) (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)

/-- The clause of a table at the lifts read off the words of its ports. -/
def LiftTabCW (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (tu : TSel R₀.readerCount) : Prop :=
  if isStrip l then CupDiagAt X (v.take (v.length / 2)) (v.length / 2) τ
  else T.liftEntryC I laws hreaders couponOutT carriesT (X.table l u v) ρ τ tu

/-- The output of a table at the lifts read off the words of its ports. -/
def liftTabFW (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (tu : TSel R₀.readerCount) : TSel R₀.readerCount :=
  T.liftEntryF I laws hreaders couponOutL (X.table l u v) ρ τ tu

/-- The lifted closing table is its word form. -/
theorem liftTabC_eq_liftTabCW (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) (ρ : H) (τ : List (Fin d))
    (tu : TSel R₀.readerCount) :
    T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ tu =
      T.LiftTabCW I laws hreaders X isStrip couponOutT carriesT l (portWordAt ws s) (portWordAt ws t) ρ τ tu := by
  unfold liftTabC LiftTabCW StripDiag
  rfl

/-- The lifted fresh table is its word form. -/
theorem liftTabF_eq_liftTabFW (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) (ρ : H) (τ : List (Fin d))
    (tu : TSel R₀.readerCount) :
    T.liftTabF I laws hreaders X ws couponOutL l s t ρ τ tu =
      T.liftTabFW I laws hreaders X couponOutL l (portWordAt ws s) (portWordAt ws t) ρ τ tu :=
  rfl

/-- **The clause of a table at the lifts reads only the words of its ports.** -/
theorem liftTabC_movedPorts {ws ws' : WordProgram} (l : ℕ) {s t s' t' : ℕ × Bool}
    (hs : portWordAt ws' s' = portWordAt ws s) (ht : portWordAt ws' t' = portWordAt ws t) (ρ : H)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount) :
    T.liftTabC I laws hreaders X ws' isStrip couponOutT carriesT l s' t' ρ τ tu =
      T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ tu := by
  rw [liftTabC_eq_liftTabCW, liftTabC_eq_liftTabCW, hs, ht]

/-- **The output of a table at the lifts reads only the words of its ports.** -/
theorem liftTabF_movedPorts {ws ws' : WordProgram} (l : ℕ) {s t s' t' : ℕ × Bool}
    (hs : portWordAt ws' s' = portWordAt ws s) (ht : portWordAt ws' t' = portWordAt ws t) (ρ : H)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount) :
    T.liftTabF I laws hreaders X ws' couponOutL l s' t' ρ τ tu =
      T.liftTabF I laws hreaders X ws couponOutL l s t ρ τ tu := by
  rw [liftTabF_eq_liftTabFW, liftTabF_eq_liftTabFW, hs, ht]

section Entries

variable {lo : Letter → Fin R₀.letters} {hd : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table₁ table₂ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))}

/-- **The clause of a table off the strips at the lifts reads only its entry**: over two expansions on the datum with
the same entry at the words of its ports, the clauses agree. -/
theorem liftTabC_congr_entry (ws : WordProgram) (l : ℕ) (hl : isStrip l = false) (s t : ℕ × Bool)
    (ht : table₁ l (portWordAt ws s) (portWordAt ws t) = table₂ l (portWordAt ws s) (portWordAt ws t)) (ρ : H)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount) :
    T.liftTabC I laws hreaders (datumExpansionAt lo hd rail table₁) ws isStrip couponOutT carriesT l s t ρ τ tu =
      T.liftTabC I laws hreaders (datumExpansionAt lo hd rail table₂) ws isStrip couponOutT carriesT l s t ρ τ tu := by
  have hst : ¬ isStrip l = true := by simp [hl]
  unfold liftTabC
  rw [ite_eq_right hst, ite_eq_right hst]
  dsimp only [datumExpansionAt]
  rw [ht]

/-- **The output of a table at the lifts reads only its entry**: over two expansions on the datum with the same entry
at the words of its ports, the outputs agree. -/
theorem liftTabF_congr_entry (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool)
    (ht : table₁ l (portWordAt ws s) (portWordAt ws t) = table₂ l (portWordAt ws s) (portWordAt ws t)) (ρ : H)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount) :
    T.liftTabF I laws hreaders (datumExpansionAt lo hd rail table₁) ws couponOutL l s t ρ τ tu =
      T.liftTabF I laws hreaders (datumExpansionAt lo hd rail table₂) ws couponOutL l s t ρ τ tu := by
  show T.liftEntryF I laws hreaders couponOutL (table₁ l (portWordAt ws s) (portWordAt ws t)) ρ τ tu =
    T.liftEntryF I laws hreaders couponOutL (table₂ l (portWordAt ws s) (portWordAt ws t)) ρ τ tu
  rw [ht]

end Entries

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An expression whose table nodes all satisfy `P`**: every table of the strip tables at the test `true`. -/
theorem tablesAll_of_stripTables {P : ℕ → ℕ × Bool → ℕ × Bool → Prop} :
    ∀ c : CExpr R.signature, (∀ x ∈ stripTables (fun _ => true) c, P x.1 x.2.1 x.2.2) → c.TablesAll P
  | .table l s t, h => h (l, s, t) (by rw [stripTables_table]; exact List.mem_singleton_self _)
  | .comp f g, h => by
      rw [stripTables_comp] at h
      exact ⟨tablesAll_of_stripTables f fun x hx => h x (List.mem_append_left _ hx),
        tablesAll_of_stripTables g fun x hx => h x (List.mem_append_right _ hx)⟩
  | .tensor f g, h => by
      rw [stripTables_tensor] at h
      exact ⟨tablesAll_of_stripTables f fun x hx => h x (List.mem_append_left _ hx),
        tablesAll_of_stripTables g fun x hx => h x (List.mem_append_right _ hx)⟩
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

/-- All tables in `P` are all tables in any weaker predicate. -/
theorem tablesAll_imp {P Q : ℕ → ℕ × Bool → ℕ × Bool → Prop} (hPQ : ∀ l s t, P l s t → Q l s t) :
    ∀ c : CExpr R.signature, c.TablesAll P → c.TablesAll Q
  | .table l s t, h => hPQ l s t h
  | .comp g h, hc => ⟨tablesAll_imp hPQ g hc.1, tablesAll_imp hPQ h hc.2⟩
  | .tensor g h, hc => ⟨tablesAll_imp hPQ g hc.1, tablesAll_imp hPQ h hc.2⟩
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

/-- **Ports moved to ports carrying the same words**: a property of the words at the table nodes passes to the
moved expression. -/
theorem tablesAll_mapAddr_words {P : ℕ → Word → Word → Prop} {ws ws' : WordProgram} (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R.signature, c.PortsMoved ws ws' f →
      c.TablesAll (fun l s t => P l (portWordAt ws s) (portWordAt ws t)) →
      (c.mapAddr f).TablesAll (fun l s t => P l (portWordAt ws' s) (portWordAt ws' t))
  | .table _ _ _, hm, h => by
      show P _ (portWordAt ws' (f _)) (portWordAt ws' (f _))
      rw [hm.1, hm.2]
      exact h
  | .comp g h, hm, hc => ⟨tablesAll_mapAddr_words f g hm.1 hc.1, tablesAll_mapAddr_words f h hm.2 hc.2⟩
  | .tensor g h, hm, hc => ⟨tablesAll_mapAddr_words f g hm.1 hc.1, tablesAll_mapAddr_words f h hm.2 hc.2⟩
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .select _, _, _ => trivial

/-- **Two expansions differing only in their tables expand an expression alike** when the tables agree at the words
of its table nodes. -/
theorem expandVars_congr_tables (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (rail : Letter → Bool) (table table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
    (ws : WordProgram) :
    ∀ c : CExpr R.signature,
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      CExpr.expandVars (datumExpansionAt lo hd rail table') ws c =
        CExpr.expandVars (datumExpansionAt lo hd rail table) ws c
  | .table l s t, h => by
      show (table' l _ _).map _ = (table l _ _).map _
      rw [h]
      rfl
  | .comp f g, h => by
      simp only [CExpr.expandVars, expandVars_congr_tables lo hd rail table table' ws f h.1,
        expandVars_congr_tables lo hd rail table table' ws g h.2]
  | .tensor f g, h => by
      simp only [CExpr.expandVars, expandVars_congr_tables lo hd rail table table' ws f h.1,
        expandVars_congr_tables lo hd rail table table' ws g h.2]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl

end Tables

section Replay

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)

/-- **The table nodes of the compiled expression of the decorated replay are the coupons of list `1` of its owners**
(Lemma 14.34): every table node satisfies `P` when every coupon of list `1` of an owner recipe does at the
addresses of its words, the coupon nodes being of list `0` and the caps without tables. -/
theorem tablesAll_compressReplayC_owners (p : MacroState) (hcap : ∀ w, (decoCapOf NT Dd p w).TableFree)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {P : ℕ → ℕ × Bool → ℕ × Bool → Prop}
    (hP : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
      P c.1 (Dd.raOf p c.2.1, false) (Dd.raOf p c.2.2, false)) :
    (compressReplayC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p).TablesAll P := by
  refine tablesAll_of_stripTables _ fun x hx => ?_
  obtain ⟨v, hv, recipe, c, hr, hc, hL, -, h1, h2, h3⟩ :=
    mem_stripTables_compressReplayC X NT T Dd (fun _ => true) p hcap hcoupon hx
  rw [h1, h2, h3]
  exact hP v hv recipe hr c hc hL

end Replay

section LiftNetwork

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (copyL : ℕ)

/-- A kept entry off COPY is an entry of the network at the lifts. -/
theorem RouteIslandC.liftTable_eq {l : ℕ} {us vs : Word} (h : D.Keep l us vs ∧ l ≠ copyL) :
    D.liftTable copyL l us vs = table l us vs := by
  have hk : (D.Keep l us vs ∧ l ≠ copyL) = True := eq_true h
  unfold RouteIslandC.liftTable
  simp only [hk, ↓reduceIte]

/-- **The network at the lifts expands an expression with moved ports as the route does** (Lemma 14.37):
when every table node of the expression reads, at its words, a kept entry off COPY, its moved expression has the same
expansion over the network at the lifts and over the expansion of the route. -/
theorem RouteIslandC.expandVars_liftX_mapAddr {wsR ws : WordProgram} (g : ℕ × Bool → ℕ × Bool)
    (cR : CExpr (C.datum f conj).signature) (hc : cR.PortsMoved wsR ws g)
    (hT : cR.TablesAll fun l s t => D.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL) :
    CExpr.expandVars (D.liftX copyL) ws (cR.mapAddr g) =
      CExpr.expandVars (C.routeExpansion f conj rail table) ws (cR.mapAddr g) := by
  have h2 : (cR.mapAddr g).TablesAll fun l s t =>
      D.liftTable copyL l (portWordAt ws s) (portWordAt ws t) = table l (portWordAt ws s) (portWordAt ws t) :=
    tablesAll_mapAddr_words (P := fun l u v => D.liftTable copyL l u v = table l u v) g cR hc
      (tablesAll_imp (fun _ _ _ h => D.liftTable_eq copyL h) cR hT)
  exact expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table (D.liftTable copyL) ws
    (cR.mapAddr g) h2

end LiftNetwork

end SymPlGH.Record.Direct
