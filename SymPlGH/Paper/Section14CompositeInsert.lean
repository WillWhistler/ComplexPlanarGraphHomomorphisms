module

public import SymPlGH.Paper.Section14CompositeDiscs

/-!
# A cup placed in the front of a disc of the family (Section 14.10, Lemma 14.43)

A cup placed at given items of the front of a disc, `(1 ⊗ cup of X ⊗ 1) ∘ T_Δ`, is pushed into the family
of discs of `Δ` (`Disc.insertCup`): at the two ends of the front a construction (C1) without local tensor
joins the disc and the disc of the bend; in a construction (C1) the cup goes into the disc `Δⱼ` whose front
it meets, also at an end of that front, or, between two legs of `Λ`, the disc of the bend becomes one more
disc of the construction; in (C2) and (C3) it goes into the disc inside, and between the two legs of a bend the bend wraps
the disc of the new bend (C2). The family stays a family of discs (`Disc.valid_insertCup`), the port is
unchanged and the cup stands at its place in the front (`Disc.front_insertCup`), and the term is the old
term followed by the cup, up to the identities of composites and juxtapositions (`Disc.term_insertCup`,
`Term.Equiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-! ## The identities of composites and juxtapositions -/

/-- **Two composites that are equal by the identities of composites and juxtapositions**: the
associativity of both, the identities as units, the identity of a string as the juxtaposition of the
identities of its parts, and the interchange of a composite of juxtapositions. -/
inductive Term.Equiv : Term W A → Term W A → Prop
  | refl (t : Term W A) : Term.Equiv t t
  | symm {s t : Term W A} : Term.Equiv s t → Term.Equiv t s
  | trans {s t u : Term W A} : Term.Equiv s t → Term.Equiv t u → Term.Equiv s u
  | comp {f f' g g' : Term W A} : Term.Equiv f f' → Term.Equiv g g' → Term.Equiv (.comp f g) (.comp f' g')
  | tensor {f f' g g' : Term W A} : Term.Equiv f f' → Term.Equiv g g' → Term.Equiv (.tensor f g) (.tensor f' g')
  | comp_assoc (f g h : Term W A) : Term.Equiv (.comp (.comp f g) h) (.comp f (.comp g h))
  | tensor_assoc (f g h : Term W A) : Term.Equiv (.tensor (.tensor f g) h) (.tensor f (.tensor g h))
  | id_comp (f : Term W A) : Term.Equiv (.comp (.ident (f.src K)) f) f
  | comp_id (f : Term W A) : Term.Equiv (.comp f (.ident (f.tgt K))) f
  | unit_tensor (f : Term W A) : Term.Equiv (.tensor (.ident []) f) f
  | tensor_unit (f : Term W A) : Term.Equiv (.tensor f (.ident [])) f
  | ident_append (u v : List W) : Term.Equiv (.ident (u ++ v)) (.tensor (.ident u) (.ident v))
  | interchange (f g h k : Term W A) : f.tgt K = h.src K → g.tgt K = k.src K →
      Term.Equiv (.comp (.tensor f g) (.tensor h k)) (.tensor (.comp f h) (.comp g k))

namespace Term.Equiv

variable {K}

theorem comp_left {f f' : Term W A} (g : Term W A) (h : Term.Equiv K f f') : Term.Equiv K (.comp f g) (.comp f' g) :=
  .comp h (.refl g)

theorem comp_right (f : Term W A) {g g' : Term W A} (h : Term.Equiv K g g') : Term.Equiv K (.comp f g) (.comp f g') :=
  .comp (.refl f) h

theorem tensor_left {f f' : Term W A} (g : Term W A) (h : Term.Equiv K f f') :
    Term.Equiv K (.tensor f g) (.tensor f' g) :=
  .tensor h (.refl g)

theorem tensor_right (f : Term W A) {g g' : Term W A} (h : Term.Equiv K g g') :
    Term.Equiv K (.tensor f g) (.tensor f g') :=
  .tensor (.refl f) h

end Term.Equiv

/-- **The cup of `X` placed at the position `n` of a string `F`**: `1 ⊗ cup of X ⊗ 1`. -/
def frontCup (n : ℕ) (F X : List W) : Term W A :=
  .tensor (.ident (F.take n)) (.tensor (.atom (K.cup X)) (.ident (F.drop n)))

theorem src_frontCup (n : ℕ) (F X : List W) : (frontCup K n F X).src K = F := by
  simp [frontCup, Term.src, K.src_cup]

theorem tgt_frontCup (n : ℕ) (F X : List W) :
    (frontCup K n F X).tgt K = F.take n ++ (X ++ dualStr K X) ++ F.drop n := by
  simp [frontCup, Term.tgt, K.tgt_cup, dualStr]

variable {K}

theorem frontCup_append_left (F G X : List W) {n : ℕ} (hn : n ≤ F.length) :
    Term.Equiv K (frontCup K n (F ++ G) X) (.tensor (frontCup K n F X) (.ident G)) := by
  unfold frontCup
  rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  refine .trans (.tensor_right _ (.tensor_right _ (.ident_append _ _))) ?_
  refine .trans (.tensor_right _ (.symm (.tensor_assoc _ _ _))) ?_
  exact .symm (.tensor_assoc _ _ _)

theorem frontCup_append_right (F G X : List W) {n : ℕ} (hn : F.length ≤ n) :
    Term.Equiv K (frontCup K n (F ++ G) X) (.tensor (.ident F) (frontCup K (n - F.length) G X)) := by
  unfold frontCup
  rw [List.take_append, List.take_of_length_le hn, List.drop_append,
    List.drop_of_length_le hn, List.nil_append]
  refine .trans (.tensor_left _ (.ident_append _ _)) ?_
  exact .tensor_assoc _ _ _

/-- A cup placed in the front of a juxtaposition within the front of the first factor goes into the first
factor. -/
theorem frontCup_tensor_left (f g : Term W A) (X : List W) {n : ℕ} (hn : n ≤ (f.tgt K).length) :
    Term.Equiv K (.comp (.tensor f g) (frontCup K n ((f.tgt K) ++ (g.tgt K)) X))
      (.tensor (.comp f (frontCup K n (f.tgt K) X)) g) := by
  refine .trans (.comp_right _ (frontCup_append_left _ _ X hn)) ?_
  refine .trans (.interchange _ _ _ _ (src_frontCup K n _ X).symm rfl) ?_
  exact .tensor_right _ (.comp_id g)

/-- A cup placed in the front of a juxtaposition after the front of the first factor goes into the second
factor. -/
theorem frontCup_tensor_right (f g : Term W A) (X : List W) {n : ℕ} (hn : (f.tgt K).length ≤ n) :
    Term.Equiv K (.comp (.tensor f g) (frontCup K n ((f.tgt K) ++ (g.tgt K)) X))
      (.tensor f (.comp g (frontCup K (n - (f.tgt K).length) (g.tgt K) X))) := by
  refine .trans (.comp_right _ (frontCup_append_right _ _ X hn)) ?_
  refine .trans (.interchange _ _ _ _ rfl (src_frontCup K _ _ X).symm) ?_
  exact .tensor_left _ (.comp_id f)

/-- A cup placed at the start of the front: the juxtaposition of the cup and the term. -/
theorem frontCup_zero (t : Term W A) (X : List W) :
    Term.Equiv K (.comp t (frontCup K 0 (t.tgt K) X)) (.tensor (.atom (K.cup X)) (.tensor t (.ident []))) := by
  unfold frontCup
  simp only [List.take_zero, List.drop_zero]
  refine .trans (.comp_right _ (.unit_tensor _)) ?_
  refine .trans (.comp_left _ (.symm (.unit_tensor t))) ?_
  refine .trans (.interchange _ _ _ _ (by simp [Term.tgt, Term.src, K.src_cup]) rfl) ?_
  refine .tensor ?_ (.trans (.comp_id t) (.symm (.tensor_unit t)))
  have := Term.Equiv.id_comp (K := K) (.atom (K.cup X))
  simpa [Term.src, K.src_cup] using this

/-- A cup placed at the end of the front: the juxtaposition of the term and the cup. -/
theorem frontCup_end (t : Term W A) (X : List W) {n : ℕ} (hn : (t.tgt K).length ≤ n) :
    Term.Equiv K (.comp t (frontCup K n (t.tgt K) X)) (.tensor t (.tensor (.atom (K.cup X)) (.ident []))) := by
  unfold frontCup
  rw [List.take_of_length_le hn, List.drop_of_length_le hn]
  refine .trans (.comp_right _ (.tensor_right _ (.tensor_unit _))) ?_
  refine .trans (.comp_left _ (.symm (.tensor_unit t))) ?_
  refine .trans (.interchange _ _ _ _ rfl (by simp [Term.tgt, Term.src, K.src_cup])) ?_
  refine .tensor (.comp_id t) ?_
  refine .trans ?_ (.symm (.tensor_unit _))
  have := Term.Equiv.id_comp (K := K) (.atom (K.cup X))
  simpa [Term.src, K.src_cup] using this

/-! ## Pushing a cup into the family -/

/-- A construction (C1) whose next item is not a disc: a string of legs of `Λ`, or nothing; a cup placed
just before it stands between two legs of `Λ` or at the end of the legs. -/
def Body.headLeg : Body W A → Bool
  | .disc _ _ => false
  | _ => true

variable (K)

mutual
/-- **The cup of `X` placed at the position `n` of the front of a disc, pushed into its family.** -/
def Disc.insertCup : Disc W A → ℕ → List W → Disc W A
  | .local p lam b, n, X =>
      if n = 0 then .local p none (.disc (.bend X) (.disc (.local p lam b) .nil))
      else if (Disc.front K (.local p lam b)).length ≤ n then .local p none (.disc (.local p lam b) (.disc (.bend X) .nil))
      else .local p lam (Body.insertCup b n X)
  | .wrap p Y chi d, n, X =>
      if n = 0 then .local p none (.disc (.bend X) (.disc (.wrap p Y chi d) .nil))
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then
        .local p none (.disc (.wrap p Y chi d) (.disc (.bend X) .nil))
      else .wrap p Y chi (Disc.insertCup d (n - Y.length) X)
  | .bend Y, n, X =>
      if n = 0 then .local [] none (.disc (.bend X) (.disc (.bend Y) .nil))
      else if (Disc.front K (.bend Y)).length ≤ n then .local [] none (.disc (.bend Y) (.disc (.bend X) .nil))
      else .wrap [] Y (.ident Y) (.bend X)
  | .pairing d L Y R pp, n, X =>
      if n = 0 then .local d.port none (.disc (.bend X) (.disc (.pairing d L Y R pp) .nil))
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then
        .local d.port none (.disc (.pairing d L Y R pp) (.disc (.bend X) .nil))
      else if n ≤ L.length then
        .pairing (Disc.insertCup d n X) (L.take n ++ (X ++ dualStr K X) ++ L.drop n) Y R pp
      else
        .pairing (Disc.insertCup d (n + 2 * Y.length) X) L Y
          (R.take (n - L.length) ++ (X ++ dualStr K X) ++ R.drop (n - L.length)) pp
  | .bendFront q d Y, n, X =>
      if n = 0 then .local q none (.disc (.bend X) (.disc (.bendFront q d Y) .nil))
      else if (Disc.front K (.bendFront q d Y)).length ≤ n then
        .local q none (.disc (.bendFront q d Y) (.disc (.bend X) .nil))
      else .bendFront q (Disc.insertCup d n X) Y

/-- The cup of `X` placed at the position `n` of the front of the discs and legs of a construction (C1). -/
def Body.insertCup : Body W A → ℕ → List W → Body W A
  | .nil, _, X => .disc (.bend X) .nil
  | .disc d r, n, X =>
      if n ≤ (Disc.front K d).length then .disc (Disc.insertCup d n X) r
      else .disc d (Body.insertCup r (n - (Disc.front K d).length) X)
  | .leg w r, n, X =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then .leg (w.take n) (.disc (.bend X) (.leg (w.drop n) r))
      else .leg w (Body.insertCup r (n - w.length) X)
end

mutual
/-- **A position of the front at which a cup can be placed**: an end of the front, or a place between two
items, between two wires of a string of legs of `Λ`, or between the two legs of a bend, not inside the
string of a band that wraps or is bent. -/
def Disc.Placeable : Disc W A → ℕ → Prop
  | .local p lam b, n => n = 0 ∨ (Disc.front K (.local p lam b)).length ≤ n ∨ Body.Placeable b n
  | .wrap p Y chi d, n => n = 0 ∨ (Disc.front K (.wrap p Y chi d)).length ≤ n ∨
      (Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧ Disc.Placeable d (n - Y.length))
  | .bend Y, n => n = 0 ∨ (Disc.front K (.bend Y)).length ≤ n ∨ n = Y.length
  | .pairing d L Y R pp, n => n = 0 ∨ (Disc.front K (.pairing d L Y R pp)).length ≤ n ∨
      (n ≤ L.length ∧ Disc.Placeable d n) ∨ (L.length < n ∧ Disc.Placeable d (n + 2 * Y.length))
  | .bendFront q d Y, n => n = 0 ∨ (Disc.front K (.bendFront q d Y)).length ≤ n ∨
      (n ≤ (Disc.front K d).length ∧ Disc.Placeable d n)

/-- A position of the front of a construction (C1) at which a cup can be placed. -/
def Body.Placeable : Body W A → ℕ → Prop
  | .nil, _ => True
  | .disc d r, n => (n ≤ (Disc.front K d).length ∧ Disc.Placeable d n) ∨
      ((Disc.front K d).length < n ∧ Body.Placeable r (n - (Disc.front K d).length))
  | .leg w r, n => n < w.length ∨ (n = w.length ∧ r.headLeg) ∨
      (¬ (n < w.length ∨ (n = w.length ∧ r.headLeg)) ∧ Body.Placeable r (n - w.length))
end

/-! ## The port, the front and the conditions -/

variable {K}

theorem Disc.port_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), (Δ.insertCup K n X).port = Δ.port
  | .local p lam b, n, X => by unfold Disc.insertCup; split_ifs <;> rfl
  | .wrap p Y chi d, n, X => by unfold Disc.insertCup; split_ifs <;> rfl
  | .bend Y, n, X => by unfold Disc.insertCup; split_ifs <;> rfl
  | .pairing d L Y R pp, n, X => by
      unfold Disc.insertCup
      split_ifs
      · rfl
      · rfl
      · exact Disc.port_insertCup d n X
      · exact Disc.port_insertCup d _ X
  | .bendFront q d Y, n, X => by unfold Disc.insertCup; split_ifs <;> rfl

theorem Body.src_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), (b.insertCup K n X).src = b.src
  | .nil, _, X => by simp [Body.insertCup, Body.src, Disc.port]
  | .disc d r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.src, Disc.port_insertCup]
      · simp [Body.src, Body.src_insertCup r]
  | .leg w r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp only [Body.src, Disc.port, List.nil_append]
        rw [← List.append_assoc, List.take_append_drop]
      · simp [Body.src, Body.src_insertCup r]

theorem Body.discs_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.discs ≤ (b.insertCup K n X).discs
  | .nil, _, X => by simp [Body.insertCup, Body.discs]
  | .disc d r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.discs]
      · have := Body.discs_insertCup r (n - (Disc.front K d).length) X
        simp [Body.discs]; omega
  | .leg w r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.discs]
      · simpa [Body.discs] using Body.discs_insertCup r (n - w.length) X

theorem Body.noLegs_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.NoLegs → (b.insertCup K n X).NoLegs
  | .nil, _, X, _ => by simp [Body.insertCup, Body.NoLegs]
  | .disc d r, n, X, h => by
      unfold Body.insertCup
      split_ifs
      · exact h
      · exact Body.noLegs_insertCup r _ X h
  | .leg _ _, _, _, h => h.elim

theorem front_start (F X D : List W) : X ++ D ++ F = F.take 0 ++ (X ++ D) ++ F.drop 0 := by simp

theorem front_end (F X D : List W) {n : ℕ} (h : F.length ≤ n) : F ++ (X ++ D) = F.take n ++ (X ++ D) ++ F.drop n := by
  rw [List.take_of_length_le h, List.drop_of_length_le h, List.append_nil]

theorem front_left (F G M : List W) {n : ℕ} (h : n ≤ F.length) :
    F.take n ++ M ++ F.drop n ++ G = (F ++ G).take n ++ M ++ (F ++ G).drop n := by
  rw [List.take_append_of_le_length h, List.drop_append_of_le_length h, List.append_assoc]

theorem front_right (F G M : List W) {n : ℕ} (h : F.length ≤ n) :
    F ++ (G.take (n - F.length) ++ M ++ G.drop (n - F.length)) = (F ++ G).take n ++ M ++ (F ++ G).drop n := by
  rw [List.take_append, List.take_of_length_le h, List.drop_append, List.drop_of_length_le h, List.nil_append]
  simp [List.append_assoc]

mutual
/-- **The cup stands at its place in the front.** -/
theorem Disc.front_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Δ.Placeable K n →
    Disc.front K (Δ.insertCup K n X) = (Disc.front K Δ).take n ++ (X ++ dualStr K X) ++ (Disc.front K Δ).drop n
  | .local p lam b, n, X, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · subst h0; simp [Disc.front, Body.front]
      · simpa [Disc.front, Body.front] using front_end _ X (dualStr K X) h1
      · have hb : Body.Placeable K b n := by
          rcases hp with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        simpa [Disc.front] using Body.front_insertCup b n X hb
  | .wrap p Y chi d, n, X, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · subst h0; simp [Disc.front, Body.front]
      · simpa [Disc.front, Body.front] using front_end _ X (dualStr K X) h1
      · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧
            Disc.Placeable K d (n - Y.length) := by
          rcases hp with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        rw [Disc.front, Disc.front, Disc.front_insertCup d _ X hpd]
        rw [← front_right Y _ _ hY, ← front_left (Disc.front K d) (dualStr K Y) _ (by omega)]
  | .bend Y, n, X, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · subst h0; simp [Disc.front, Body.front]
      · simpa [Disc.front, Body.front] using front_end _ X (dualStr K X) h1
      · have hn : n = Y.length := by
          rcases hp with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        subst hn
        simp [Disc.front]
  | .pairing d L Y R pp, n, X, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1 h2
      · subst h0; simp [Disc.front, Body.front]
      · simpa [Disc.front, Body.front] using front_end _ X (dualStr K X) h1
      · simp only [Disc.front]
        exact front_left L R _ h2
      · simp only [Disc.front]
        exact front_right L R _ (by omega)
  | .bendFront q d Y, n, X, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · subst h0; simp [Disc.front, Body.front]
      · simpa [Disc.front, Body.front] using front_end _ X (dualStr K X) h1
      · obtain ⟨hn, hpd⟩ : n ≤ (Disc.front K d).length ∧ Disc.Placeable K d n := by
          rcases hp with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        rw [Disc.front, Disc.front, Disc.front_insertCup d n X hpd]
        exact front_left _ _ _ hn

/-- The cup stands at its place in the front of a construction (C1). -/
theorem Body.front_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.Placeable K n →
    Body.front K (b.insertCup K n X) = (Body.front K b).take n ++ (X ++ dualStr K X) ++ (Body.front K b).drop n
  | .nil, n, X, _ => by simp [Body.insertCup, Body.front, Disc.front]
  | .disc d r, n, X, hp => by
      unfold Body.insertCup
      split_ifs with h1
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h | h
          · exact h.2
          · omega
        rw [Body.front, Body.front, Disc.front_insertCup d n X hpd]
        exact front_left _ _ _ h1
      · have hpr : Body.Placeable K r (n - (Disc.front K d).length) := by
          rcases hp with h | h
          · omega
          · exact h.2
        rw [Body.front, Body.front, Body.front_insertCup r _ X hpr]
        exact front_right _ _ _ (by omega)
  | .leg w r, n, X, hp => by
      unfold Body.insertCup
      split_ifs with h1
      · have hn : n ≤ w.length := by rcases h1 with h | h <;> omega
        simp only [Body.front, Disc.front]
        rw [← front_left w (Body.front K r) _ hn]
        simp [List.append_assoc]
      · have hpr : Body.Placeable K r (n - w.length) := by
          rcases hp with h | h | h
          · exact absurd (.inl h) h1
          · exact absurd (.inr h) h1
          · exact h.2
        rw [Body.front, Body.front, Body.front_insertCup r _ X hpr]
        exact front_right _ _ _ (by omega)
end

theorem valid_start (Δ : Disc W A) (X : List W) (hX : ∀ w ∈ X, ¬ K.colour w) (h : Δ.Valid K) :
    (Disc.local Δ.port none (.disc (.bend X) (.disc Δ .nil))).Valid K :=
  ⟨⟨hX, h, trivial⟩, trivial, by simp [Body.src, Disc.port], by simp [Body.discs]⟩

theorem valid_end (Δ : Disc W A) (X : List W) (hX : ∀ w ∈ X, ¬ K.colour w) (h : Δ.Valid K) :
    (Disc.local Δ.port none (.disc Δ (.disc (.bend X) .nil))).Valid K :=
  ⟨⟨h, hX, trivial⟩, trivial, by simp [Body.src, Disc.port], by simp [Body.discs]⟩

mutual
/-- **The disc with the cup is again a disc of the family**, with the same port. -/
theorem Disc.valid_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), (∀ w ∈ X, ¬ K.colour w) →
    Δ.Valid K → Δ.Placeable K n → (Δ.insertCup K n X).Valid K
  | .local p lam b, n, X, hX, h, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · exact valid_start (.local p lam b) X hX h
      · exact valid_end (.local p lam b) X hX h
      · have hb : Body.Placeable K b n := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        cases lam with
        | none =>
            obtain ⟨vb, nl, hpb, hd⟩ := h
            exact ⟨Body.valid_insertCup b n X hX vb hb, Body.noLegs_insertCup b n X nl,
              by rw [Body.src_insertCup, hpb], le_trans hd (Body.discs_insertCup b n X)⟩
        | some l =>
            obtain ⟨vb, il, tl, sl, gl, al⟩ := h
            exact ⟨Body.valid_insertCup b n X hX vb hb, il, tl, sl, by rw [Body.src_insertCup, gl],
              al.imp_right fun hd => le_trans hd (Body.discs_insertCup b n X)⟩
  | .wrap p Y chi d, n, X, hX, h, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · exact valid_start (.wrap p Y chi d) X hX h
      · exact valid_end (.wrap p Y chi d) X hX h
      · obtain ⟨-, -, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧
            Disc.Placeable K d (n - Y.length) := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        obtain ⟨vd, c1, c2, c3, c4, c5, c6⟩ := h
        refine ⟨Disc.valid_insertCup d _ X hX vd hpd, c1, c2, c3, ?_, ?_, c6⟩
        · rw [Disc.port_insertCup]; exact c4
        · rw [Disc.port_insertCup]; exact c5
  | .bend Y, n, X, hX, h, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · exact valid_start (.bend Y) X hX h
      · exact valid_end (.bend Y) X hX h
      · exact ⟨hX, .ident Y, trivial, by simp [Term.src], by simp [Term.tgt, Disc.port], by simp [Disc.port], h⟩
  | .pairing d L Y R pp, n, X, hX, h, hp => by
      obtain ⟨vd, hf, c1, c2, c3⟩ := h
      unfold Disc.insertCup
      split_ifs with h0 h1 h2
      · exact valid_start (.pairing d L Y R pp) X hX ⟨vd, hf, c1, c2, c3⟩
      · exact valid_end (.pairing d L Y R pp) X hX ⟨vd, hf, c1, c2, c3⟩
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'.2
          · omega
        refine ⟨Disc.valid_insertCup d n X hX vd hpd, ?_, c1, c2, c3⟩
        rw [Disc.front_insertCup d n X hpd, hf]
        have e : L ++ Y ++ dualStr K Y ++ R = L ++ (Y ++ dualStr K Y ++ R) := by simp
        rw [e, ← front_left L (Y ++ dualStr K Y ++ R) _ h2]
        simp [List.append_assoc]
      · have hpd : Disc.Placeable K d (n + 2 * Y.length) := by
          rcases hp with h' | h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · omega
          · exact h'.2
        refine ⟨Disc.valid_insertCup d _ X hX vd hpd, ?_, c1, c2, c3⟩
        have hYl : (dualStr K Y).length = Y.length := by simp [dualStr]
        rw [Disc.front_insertCup d _ X hpd, hf]
        have e : L ++ Y ++ dualStr K Y ++ R = (L ++ Y ++ dualStr K Y) ++ R := rfl
        rw [e, ← front_right (L ++ Y ++ dualStr K Y) R _ (by simp [hYl]; omega)]
        have e2 : n + 2 * Y.length - (L ++ Y ++ dualStr K Y).length = n - L.length := by
          simp [hYl]; omega
        rw [e2]
  | .bendFront q d Y, n, X, hX, h, hp => by
      unfold Disc.insertCup
      split_ifs with h0 h1
      · exact valid_start (.bendFront q d Y) X hX h
      · exact valid_end (.bendFront q d Y) X hX h
      · obtain ⟨-, hpd⟩ : n ≤ (Disc.front K d).length ∧ Disc.Placeable K d n := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        obtain ⟨vd, c1, c2⟩ := h
        exact ⟨Disc.valid_insertCup d n X hX vd hpd, by rw [Disc.port_insertCup]; exact c1, c2⟩

/-- The construction (C1) with the cup is again a construction (C1). -/
theorem Body.valid_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), (∀ w ∈ X, ¬ K.colour w) →
    b.Valid K → b.Placeable K n → (b.insertCup K n X).Valid K
  | .nil, _, X, hX, _, _ => ⟨hX, trivial⟩
  | .disc d r, n, X, hX, h, hp => by
      unfold Body.insertCup
      split_ifs with h1
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        exact ⟨Disc.valid_insertCup d n X hX h.1 hpd, h.2⟩
      · have hpr : Body.Placeable K r (n - (Disc.front K d).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        exact ⟨h.1, Body.valid_insertCup r _ X hX h.2 hpr⟩
  | .leg w r, n, X, hX, h, hp => by
      unfold Body.insertCup
      split_ifs with h1
      · exact ⟨hX, h⟩
      · have hpr : Body.Placeable K r (n - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        exact Body.valid_insertCup r _ X hX h hpr
end

/-! ## The gaps after a cup is placed -/

theorem len_dualStr (X : List W) : (dualStr K X).length = X.length := by simp [dualStr]

theorem len_front_insertCup (Δ : Disc W A) (n : ℕ) (X : List W) (hp : Δ.Placeable K n) (hn : n ≤ (Disc.front K Δ).length) :
    (Disc.front K (Δ.insertCup K n X)).length = (Disc.front K Δ).length + 2 * X.length := by
  rw [Disc.front_insertCup Δ n X hp]; simp [len_dualStr]; omega

theorem len_body_front_insertCup (b : Body W A) (n : ℕ) (X : List W) (hp : b.Placeable K n) (hn : n ≤ (Body.front K b).length) :
    (Body.front K (b.insertCup K n X)).length = (Body.front K b).length + 2 * X.length := by
  rw [Body.front_insertCup b n X hp]; simp [len_dualStr]; omega

theorem Body.headLeg_insertCup (r : Body W A) (n : ℕ) (X : List W) (hr : r ≠ .nil) :
    (r.insertCup K n X).headLeg = r.headLeg := by
  cases r with
  | nil => exact absurd rfl hr
  | disc d r => unfold Body.insertCup; split_ifs <;> rfl
  | leg w r => unfold Body.insertCup; split_ifs <;> rfl

theorem bend_placeable (X : List W) (m : ℕ) (h : m = 0 ∨ m = X.length ∨ 2 * X.length ≤ m) :
    (Disc.bend X : Disc W A).Placeable K m := by
  simp only [Disc.Placeable, Disc.front, List.length_append, len_dualStr]; omega

mutual
/-- **The gaps of the front after a cup is placed**: the gaps before the cup, the gap between its two legs, and
the gaps after it, shifted by the two legs. -/
theorem Disc.placeable_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W) (m : ℕ), Δ.Valid K →
    n ≤ (Disc.front K Δ).length → Δ.Placeable K n →
    ((m ≤ n ∧ Δ.Placeable K m) ∨ m = n + X.length ∨ (n + 2 * X.length ≤ m ∧ Δ.Placeable K (m - 2 * X.length))) →
    (Δ.insertCup K n X).Placeable K m
  | Δ, n, X, m, hv, hn, hp, hm => by
      have wstart : n = 0 → (Disc.local Δ.port none (.disc (.bend X) (.disc Δ .nil))).Placeable K m := by
        intro h0
        subst h0
        simp only [Disc.Placeable, Body.Placeable, Disc.front, Body.front, List.length_append, len_dualStr,
          List.length_nil]
        rcases hm with ⟨h1, -⟩ | h1 | ⟨h1, h2⟩
        · omega
        · right; right; left; exact ⟨by omega, by omega⟩
        · by_cases e : m = 2 * X.length
          · right; right; left; exact ⟨by omega, by omega⟩
          · right; right; right; refine ⟨by omega, ?_⟩
            by_cases e2 : m - (X.length + X.length) ≤ (Disc.front K Δ).length
            · left; exact ⟨e2, by rw [show m - (X.length + X.length) = m - 2 * X.length by omega]; exact h2⟩
            · right; exact ⟨by omega, trivial⟩
      have wend : (Disc.front K Δ).length ≤ n →
          (Disc.local Δ.port none (.disc Δ (.disc (.bend X) .nil))).Placeable K m := by
        intro h1
        simp only [Disc.Placeable, Body.Placeable, Disc.front, Body.front, List.length_append, len_dualStr,
          List.length_nil]
        rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, -⟩
        · right; right; left; exact ⟨by omega, h3⟩
        · by_cases e : X.length = 0
          · right; right; left
            refine ⟨by omega, ?_⟩
            have : m = (Disc.front K Δ).length := by omega
            rw [this]
            cases Δ <;> simp [Disc.Placeable]
          · right; right; right
            exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
        · right; left; omega
      match Δ, hv, hn, hp, hm with
      | .local p lam b, hv, hn, hp, hm =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact wstart h0
          · exact wend h1
          · have hb : Body.Placeable K b n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have hF : (Disc.front K (Disc.local p lam b)).length = (Body.front K b).length := rfl
            have hvb : Body.Valid K b := by
              cases lam with
              | none => exact hv.1
              | some _ => exact hv.1
            simp only [Disc.Placeable]
            rw [show Disc.front K (Disc.local p lam (b.insertCup K n X)) = Body.front K (b.insertCup K n X) from rfl,
              len_body_front_insertCup b n X hb (by omega)]
            rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
            · rcases h3 with h3 | h3 | h3
              · left; exact h3
              · omega
              · right; right; exact Body.placeable_insertCup b n X m hvb (by omega) hb (.inl ⟨h2, h3⟩)
            · right; right; exact Body.placeable_insertCup b n X m hvb (by omega) hb (.inr (.inl h2))
            · rcases h3 with h3 | h3 | h3
              · omega
              · right; left; rw [hF] at h3; omega
              · right; right; exact Body.placeable_insertCup b n X m hvb (by omega) hb (.inr (.inr ⟨h2, h3⟩))
      | .wrap p Y chi d, hv, hn, hp, hm =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact wstart h0
          · exact wend h1
          · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧
                Disc.Placeable K d (n - Y.length) := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have lF : (Disc.front K (Disc.wrap p Y chi d)).length = Y.length + (Disc.front K d).length + Y.length := by
              simp [Disc.front, len_dualStr]; omega
            have lF' := len_front_insertCup d (n - Y.length) X hpd (by omega)
            simp only [Disc.Placeable]
            have lN : (Disc.front K (Disc.wrap p Y chi (d.insertCup K (n - Y.length) X))).length =
                Y.length + ((Disc.front K d).length + 2 * X.length) + Y.length := by
              simp only [Disc.front, List.length_append, len_dualStr]; omega
            rw [lN]
            rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
            · simp only [Disc.Placeable] at h3
              rcases h3 with h3 | h3 | ⟨h4, h5, h6⟩
              · left; exact h3
              · omega
              · right; right
                refine ⟨h4, by omega, Disc.placeable_insertCup d _ X _ hv.1 (by omega) hpd (.inl ⟨by omega, h6⟩)⟩
            · right; right
              refine ⟨by omega, by omega, Disc.placeable_insertCup d _ X _ hv.1 (by omega) hpd (.inr (.inl (by omega)))⟩
            · simp only [Disc.Placeable] at h3
              rcases h3 with h3 | h3 | ⟨h4, h5, h6⟩
              · omega
              · right; left; rw [lF] at h3; omega
              · right; right
                refine ⟨by omega, by omega, Disc.placeable_insertCup d _ X _ hv.1 (by omega) hpd (.inr (.inr ⟨by omega, ?_⟩))⟩
                rw [show m - Y.length - 2 * X.length = m - 2 * X.length - Y.length by omega]; exact h6
      | .bend Y, hv, hn, hp, hm =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact wstart h0
          · exact wend h1
          · have hnY : n = Y.length := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have lB : (Disc.front K (Disc.bend Y : Disc W A)).length = 2 * Y.length := by
              simp [Disc.front, len_dualStr]; omega
            simp only [Disc.Placeable, Disc.front, List.length_append, len_dualStr]
            rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
            · simp only [Disc.Placeable, lB] at h3
              rcases h3 with h3 | h3 | h3
              · left; exact h3
              · omega
              · right; right; refine ⟨by omega, by omega, Or.inl (by omega)⟩
            · right; right; refine ⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩
            · simp only [Disc.Placeable, lB] at h3
              rcases h3 with h3 | h3 | h3
              · omega
              · right; left; omega
              · right; right; refine ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
      | .pairing d L Y R pp, hv, hn, hp, hm =>
          unfold Disc.insertCup
          split_ifs with h0 h1 h2
          · exact wstart h0
          · exact wend h1
          · have hpd : Disc.Placeable K d n := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'.2
              · omega
            obtain ⟨vd, hf, -, -, -⟩ := hv
            have ldF : (Disc.front K d).length = L.length + 2 * Y.length + R.length := by
              rw [hf]; simp [len_dualStr]; omega
            have lF : (Disc.front K (Disc.pairing d L Y R pp)).length = L.length + R.length := by simp [Disc.front]
            rw [lF] at h1
            simp only [Disc.Placeable, Disc.front, List.length_append, len_dualStr, List.length_take,
              List.length_drop]
            simp only [Disc.Placeable, Disc.front, List.length_append] at hm
            rcases hm with ⟨h3, h4⟩ | h3 | ⟨h3, h4⟩
            · rcases h4 with h4 | h4 | ⟨h5, h6⟩ | ⟨h5, h6⟩
              · left; exact h4
              · omega
              · right; right; left
                exact ⟨by omega, Disc.placeable_insertCup d n X m vd (by omega) hpd (.inl ⟨h3, h6⟩)⟩
              · omega
            · right; right; left
              exact ⟨by omega, Disc.placeable_insertCup d n X m vd (by omega) hpd (.inr (.inl h3))⟩
            · rcases h4 with h4 | h4 | ⟨h5, h6⟩ | ⟨h5, h6⟩
              · omega
              · right; left; omega
              · right; right; left
                exact ⟨by omega, Disc.placeable_insertCup d n X m vd (by omega) hpd (.inr (.inr ⟨h3, h6⟩))⟩
              · right; right; right
                refine ⟨by omega, Disc.placeable_insertCup d n X _ vd (by omega) hpd (.inr (.inr ⟨by omega, ?_⟩))⟩
                rw [show m + 2 * Y.length - 2 * X.length = m - 2 * X.length + 2 * Y.length by omega]; exact h6
          · have hpd : Disc.Placeable K d (n + 2 * Y.length) := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · omega
              · exact h'.2
            obtain ⟨vd, hf, -, -, -⟩ := hv
            have ldF : (Disc.front K d).length = L.length + 2 * Y.length + R.length := by
              rw [hf]; simp [len_dualStr]; omega
            have lF : (Disc.front K (Disc.pairing d L Y R pp)).length = L.length + R.length := by simp [Disc.front]
            rw [lF] at h1
            simp only [Disc.Placeable, Disc.front, List.length_append, len_dualStr, List.length_take,
              List.length_drop]
            simp only [Disc.Placeable, Disc.front, List.length_append] at hm
            rcases hm with ⟨h3, h4⟩ | h3 | ⟨h3, h4⟩
            · rcases h4 with h4 | h4 | ⟨h5, h6⟩ | ⟨h5, h6⟩
              · left; exact h4
              · omega
              · right; right; left
                exact ⟨h5, Disc.placeable_insertCup d _ X m vd (by omega) hpd (.inl ⟨by omega, h6⟩)⟩
              · right; right; right
                exact ⟨h5, Disc.placeable_insertCup d _ X _ vd (by omega) hpd (.inl ⟨by omega, h6⟩)⟩
            · right; right; right
              refine ⟨by omega, Disc.placeable_insertCup d _ X _ vd (by omega) hpd (.inr (.inl (by omega)))⟩
            · rcases h4 with h4 | h4 | ⟨h5, h6⟩ | ⟨h5, h6⟩
              · omega
              · right; left; omega
              · omega
              · right; right; right
                refine ⟨by omega, Disc.placeable_insertCup d _ X _ vd (by omega) hpd (.inr (.inr ⟨by omega, ?_⟩))⟩
                rw [show m + 2 * Y.length - 2 * X.length = m - 2 * X.length + 2 * Y.length by omega]; exact h6
      | .bendFront q d Y, hv, hn, hp, hm =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact wstart h0
          · exact wend h1
          · obtain ⟨hnd, hpd⟩ : n ≤ (Disc.front K d).length ∧ Disc.Placeable K d n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have lF' := len_front_insertCup d n X hpd hnd
            have lF : (Disc.front K (Disc.bendFront q d Y)).length = (Disc.front K d).length + Y.length := by
              simp [Disc.front, len_dualStr]
            simp only [Disc.Placeable]
            have lN : (Disc.front K (Disc.bendFront q (d.insertCup K n X) Y)).length =
                (Disc.front K d).length + 2 * X.length + Y.length := by
              simp only [Disc.front, List.length_append, len_dualStr]; omega
            rw [lN, lF']
            rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
            · simp only [Disc.Placeable] at h3
              rcases h3 with h3 | h3 | ⟨h4, h5⟩
              · left; exact h3
              · omega
              · right; right; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 hnd hpd (.inl ⟨h2, h5⟩)⟩
            · right; right; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 hnd hpd (.inr (.inl h2))⟩
            · simp only [Disc.Placeable] at h3
              rcases h3 with h3 | h3 | ⟨h4, h5⟩
              · omega
              · right; left; rw [lF] at h3; omega
              · right; right; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 hnd hpd (.inr (.inr ⟨h2, h5⟩))⟩

/-- The gaps of the front of a construction (C1) after a cup is placed. -/
theorem Body.placeable_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W) (m : ℕ), b.Valid K →
    n ≤ (Body.front K b).length → b.Placeable K n →
    ((m ≤ n ∧ b.Placeable K m) ∨ m = n + X.length ∨ (n + 2 * X.length ≤ m ∧ b.Placeable K (m - 2 * X.length))) →
    (b.insertCup K n X).Placeable K m
  | .nil, n, X, m, _, hn, _, hm => by
      simp only [Body.front, List.length_nil] at hn
      simp only [Body.insertCup, Body.Placeable, Disc.front, List.length_append, len_dualStr]
      by_cases e : m ≤ X.length + X.length
      · left; exact ⟨e, bend_placeable X m (by omega)⟩
      · right; exact ⟨by omega, trivial⟩
  | .disc d r, n, X, m, hv, hn, hp, hm => by
      unfold Body.insertCup
      split_ifs with h1
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        have lF' := len_front_insertCup d n X hpd h1
        simp only [Body.Placeable, lF']
        rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
        · rcases h3 with ⟨h4, h5⟩ | ⟨h4, -⟩
          · left; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 h1 hpd (.inl ⟨h2, h5⟩)⟩
          · omega
        · left; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 h1 hpd (.inr (.inl h2))⟩
        · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · left; exact ⟨by omega, Disc.placeable_insertCup d n X m hv.1 h1 hpd (.inr (.inr ⟨h2, h5⟩))⟩
          · right; refine ⟨by omega, ?_⟩
            rw [show m - ((Disc.front K d).length + 2 * X.length) = m - 2 * X.length - (Disc.front K d).length by omega]
            exact h5
      · have hpr : Body.Placeable K r (n - (Disc.front K d).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        have hnr : n - (Disc.front K d).length ≤ (Body.front K r).length := by
          simp only [Body.front, List.length_append] at hn; omega
        simp only [Body.Placeable]
        rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
        · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · left; exact ⟨h4, h5⟩
          · right; exact ⟨h4, Body.placeable_insertCup r _ X _ hv.2 hnr hpr (.inl ⟨by omega, h5⟩)⟩
        · right; exact ⟨by omega, Body.placeable_insertCup r _ X _ hv.2 hnr hpr (.inr (.inl (by omega)))⟩
        · rcases h3 with ⟨h4, -⟩ | ⟨h4, h5⟩
          · omega
          · right; refine ⟨by omega, Body.placeable_insertCup r _ X _ hv.2 hnr hpr (.inr (.inr ⟨by omega, ?_⟩))⟩
            rw [show m - (Disc.front K d).length - 2 * X.length = m - 2 * X.length - (Disc.front K d).length by omega]
            exact h5
  | .leg w r, n, X, m, hv, hn, hp, hm => by
      unfold Body.insertCup
      split_ifs with h1
      · have hnw : n ≤ w.length := by rcases h1 with h' | h' <;> omega
        simp only [Body.Placeable, Body.headLeg, List.length_take, Nat.min_eq_left hnw, Disc.front,
          List.length_append, len_dualStr, List.length_drop]
        rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
        · by_cases e : m < n
          · left; exact e
          · right; right; refine ⟨by simp; omega, Or.inl ⟨by omega, bend_placeable X _ (by omega)⟩⟩
        · right; right; refine ⟨by simp; omega, Or.inl ⟨by omega, bend_placeable X _ (by omega)⟩⟩
        · right; right; refine ⟨by simp; omega, ?_⟩
          by_cases e : m - n ≤ X.length + X.length
          · left; exact ⟨e, bend_placeable X _ (by omega)⟩
          · right; refine ⟨by omega, ?_⟩
            simp only [Body.Placeable] at h3
            rcases h3 with h3 | h3 | ⟨h4, h5⟩
            · left; omega
            · right; left; exact ⟨by omega, h3.2⟩
            · right; right
              refine ⟨fun hc => h4 (hc.elim (fun hc => .inl (by omega)) (fun hc => .inr ⟨by omega, hc.2⟩)), ?_⟩
              rw [show m - n - (X.length + X.length) - (w.length - n) = m - 2 * X.length - w.length by omega]
              exact h5
      · have hr : r ≠ .nil := by
          rintro rfl
          simp only [Body.front, List.append_nil] at hn
          exact h1 (by simp [Body.headLeg]; omega)
        have hl := Body.headLeg_insertCup (K := K) r (n - w.length) X hr
        have hpr : Body.Placeable K r (n - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        have hnr : n - w.length ≤ (Body.front K r).length := by
          simp only [Body.front, List.length_append] at hn; omega
        have hnw : w.length ≤ n := by
          by_contra hc; exact h1 (.inl (by omega))
        simp only [Body.Placeable, hl]
        rcases hm with ⟨h2, h3⟩ | h2 | ⟨h2, h3⟩
        · simp only [Body.Placeable] at h3
          rcases h3 with h3 | h3 | ⟨h4, h5⟩
          · left; exact h3
          · right; left; exact h3
          · right; right; exact ⟨h4, Body.placeable_insertCup r _ X _ hv hnr hpr (.inl ⟨by omega, h5⟩)⟩
        · right; right
          refine ⟨fun hc => h1 (hc.elim (fun hc => .inl (by omega)) (fun hc => .inr ⟨by omega, hc.2⟩)),
            Body.placeable_insertCup r _ X _ hv hnr hpr (.inr (.inl (by omega)))⟩
        · simp only [Body.Placeable] at h3
          right; right
          rcases h3 with h3 | h3 | ⟨h4, h5⟩
          · omega
          · exact absurd (.inr ⟨by omega, h3.2⟩) h1
          · refine ⟨fun hc => h4 (hc.elim (fun hc => .inl (by omega)) (fun hc => ?_)),
              Body.placeable_insertCup r _ X _ hv hnr hpr (.inr (.inr ⟨by omega, ?_⟩))⟩
            · by_cases e : X.length = 0
              · exact .inr ⟨by omega, hc.2⟩
              · exact absurd (.inr ⟨by omega, hc.2⟩) h1
            · rw [show m - w.length - 2 * X.length = m - 2 * X.length - w.length by omega]; exact h5
end

/-! ## The term with the cup -/

theorem Term.Equiv.id_comp' {u : List W} (f : Term W A) (h : f.src K = u) :
    Term.Equiv K (.comp (.ident u) f) f := h ▸ .id_comp f

theorem Term.Equiv.comp_id' {u : List W} (f : Term W A) (h : f.tgt K = u) :
    Term.Equiv K (.comp f (.ident u)) f := h ▸ .comp_id f

theorem Term.Equiv.interchange' {f g h k : Term W A} (e1 : f.tgt K = h.src K) (e2 : g.tgt K = k.src K) :
    Term.Equiv K (.comp (.tensor f g) (.tensor h k)) (.tensor (.comp f h) (.comp g k)) :=
  .interchange f g h k e1 e2

theorem tgt_frontCup' (n : ℕ) (F X : List W) :
    (frontCup K n F X).tgt K = F.take n ++ (X ++ dualStr K X ++ F.drop n) := by
  simp [frontCup, Term.tgt, K.tgt_cup, dualStr]

mutual
/-- **The term of the disc with the cup is the term of the disc followed by the cup**, by the identities of
composites and juxtapositions. -/
theorem Disc.term_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Δ.Valid K → Δ.Placeable K n →
    Term.Equiv K (Disc.term K (Δ.insertCup K n X)) (.comp (Disc.term K Δ) (frontCup K n (Disc.front K Δ) X))
  | Δ, n, X, h, hp => by
      have ht := (Disc.term_typed K Δ h).2.2
      have start : n = 0 → Term.Equiv K (Disc.term K (.local Δ.port none (.disc (.bend X) (.disc Δ .nil))))
          (.comp (Disc.term K Δ) (frontCup K n (Disc.front K Δ) X)) := by
        intro h0; subst h0
        rw [← ht]
        exact .symm (frontCup_zero _ X)
      have fin : (Disc.front K Δ).length ≤ n → Term.Equiv K
          (Disc.term K (.local Δ.port none (.disc Δ (.disc (.bend X) .nil))))
          (.comp (Disc.term K Δ) (frontCup K n (Disc.front K Δ) X)) := by
        intro h1
        rw [← ht] at h1 ⊢
        exact .symm (frontCup_end _ X h1)
      match Δ, h, hp with
      | .local p lam b, h, hp =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · have hb : Body.Placeable K b n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            cases lam with
            | none => exact Body.term_insertCup b n X h.1 hb
            | some l =>
                exact .trans (.comp_right _ (Body.term_insertCup b n X h.1 hb)) (.symm (.comp_assoc _ _ _))
      | .wrap p Y chi d, h, hp =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧
                Disc.Placeable K d (n - Y.length) := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have hdt := (Disc.term_typed K d h.1).2.2
            have IH := Disc.term_insertCup d (n - Y.length) X h.1 hpd
            simp only [Disc.term, Disc.front]
            refine .trans ?_ (.symm (.trans (.comp_assoc _ _ _) (.comp_right _ (.comp_assoc _ _ _))))
            refine .comp_right _ (.comp_right _ ?_)
            have e1 := frontCup_tensor_right (K := K) (.ident Y) (.tensor (Disc.term K d) (.ident (dualStr K Y))) X
              (n := n) (by simpa [Term.tgt] using hY)
            simp only [Term.tgt, hdt] at e1
            refine .symm (.trans e1 (.tensor_right _ ?_))
            have e2 := frontCup_tensor_left (K := K) (Disc.term K d) (.ident (dualStr K Y)) X
              (n := n - Y.length) (by rw [hdt]; omega)
            simp only [Term.tgt, hdt] at e2
            exact .trans e2 (.tensor_left _ (.symm IH))
      | .bend Y, h, hp =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · have hn : n = Y.length := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            subst hn
            simp only [Disc.term, Disc.front, frontCup, List.take_left', List.drop_left']
            refine .comp (.unit_tensor _) ?_
            refine .trans (.comp_left _ (.symm (.ident_append _ _))) ?_
            exact .id_comp' _ (by simp [Term.src, K.src_cup])
      | .pairing d L Y R pp, h, hp =>
          obtain ⟨vd, hf, c1, c2, c3⟩ := h
          unfold Disc.insertCup
          split_ifs with h0 h1 h2
          · exact start h0
          · exact fin h1
          · have hpd : Disc.Placeable K d n := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'.2
              · omega
            have IH := Disc.term_insertCup d n X vd hpd
            simp only [Disc.term, Disc.front]
            refine .trans (.comp_left _ IH) (.trans (.comp_assoc _ _ _) ?_)
            refine .trans ?_ (.symm (.comp_assoc _ _ _))
            refine .comp_right _ ?_
            rw [hf]
            have eM : L ++ Y ++ dualStr K Y ++ R = L ++ (Y ++ dualStr K Y ++ R) := by simp
            rw [eM]
            refine .trans (.comp_left _ (frontCup_append_left _ _ X h2)) ?_
            refine .trans (.interchange' ?_ ?_) ?_
            · rw [tgt_frontCup]; simp [Term.src]
            · simp [Term.src, Term.tgt, c2]
            refine .trans (.tensor (.comp_id' _ ?_) (.id_comp' _ ?_)) ?_
            · rw [tgt_frontCup]
            · simp [Term.src, c2]
            refine .symm (.trans (.comp_right _ (frontCup_append_left _ _ X h2)) ?_)
            refine .trans (.interchange' ?_ ?_) ?_
            · rw [src_frontCup]; rfl
            · simp [Term.tgt, Term.src, c3]
            exact .tensor (.id_comp' _ (src_frontCup K n L X)) (.comp_id' _ (by simp [Term.tgt, c3]))
          · have hpd : Disc.Placeable K d (n + 2 * Y.length) := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · omega
              · exact h'.2
            have hYl : (dualStr K Y).length = Y.length := by simp [dualStr]
            have IH := Disc.term_insertCup d _ X vd hpd
            simp only [Disc.term, Disc.front]
            refine .trans (.comp_left _ IH) (.trans (.comp_assoc _ _ _) ?_)
            refine .trans ?_ (.symm (.comp_assoc _ _ _))
            refine .comp_right _ ?_
            rw [hf]
            have hle : (L ++ Y ++ dualStr K Y).length ≤ n + 2 * Y.length := by simp [hYl]; omega
            have e2 : n + 2 * Y.length - (L ++ Y ++ dualStr K Y).length = n - L.length := by simp [hYl]; omega
            have hle' : L.length ≤ n := by omega
            refine .trans (.comp_left _ (frontCup_append_right _ _ X hle)) ?_
            rw [e2, show L ++ Y ++ dualStr K Y = L ++ (Y ++ dualStr K Y) by simp]
            refine .trans (.comp_left _ (.trans (.tensor_left _ (.ident_append _ _)) (.tensor_assoc _ _ _))) ?_
            refine .trans (.interchange' rfl ?_) ?_
            · simp [Term.tgt, Term.src, c2, tgt_frontCup]
            refine .trans (.tensor (.comp_id' _ rfl) (.interchange' ?_ ?_)) ?_
            · simp [Term.tgt, Term.src, c2]
            · simp [Term.src, tgt_frontCup]
            refine .trans (.tensor_right _ (.tensor (.id_comp' _ (by simp [Term.src, c2]))
              (.comp_id' _ (by simp [tgt_frontCup])))) ?_
            refine .symm (.trans (.comp_right _ (frontCup_append_right _ _ X hle')) ?_)
            refine .trans (.interchange' rfl ?_) ?_
            · simp [Term.tgt, c3, src_frontCup]
            refine .tensor (.comp_id' _ rfl) ?_
            refine .trans (.comp_right _ (.symm (.unit_tensor _))) ?_
            refine .trans (.interchange' ?_ ?_) ?_
            · simp [Term.tgt, c3, Term.src]
            · simp [Term.tgt, src_frontCup]
            exact .tensor (.comp_id' _ (by simp [Term.tgt, c3])) (.id_comp' _ (src_frontCup K _ R X))
      | .bendFront q d Y, h, hp =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · obtain ⟨hn, hpd⟩ : n ≤ (Disc.front K d).length ∧ Disc.Placeable K d n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have hdt := (Disc.term_typed K d h.1).2.2
            have IH := Disc.term_insertCup d n X h.1 hpd
            simp only [Disc.term, Disc.front]
            refine .trans ?_ (.symm (.comp_assoc _ _ _))
            refine .comp_right _ ?_
            have e := frontCup_tensor_left (K := K) (Disc.term K d) (.ident (dualStr K Y)) X
              (n := n) (by rw [hdt]; exact hn)
            simp only [Term.tgt, hdt] at e
            exact .symm (.trans e (.tensor_left _ (.symm IH)))

/-- The term of the construction (C1) with the cup is its term followed by the cup. -/
theorem Body.term_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.Valid K → b.Placeable K n →
    Term.Equiv K (Body.term K (b.insertCup K n X)) (.comp (Body.term K b) (frontCup K n (Body.front K b) X))
  | .nil, n, X, _, _ => by
      simp only [Body.insertCup, Body.term, Body.front, Disc.term]
      refine .symm (.trans (.id_comp' _ (src_frontCup K n [] X)) ?_)
      simp only [frontCup, List.take_nil, List.drop_nil]
      exact .unit_tensor _
  | .disc d r, n, X, h, hp => by
      have hdt := (Disc.term_typed K d h.1).2.2
      have hrt := (Body.term_typed K r h.2).2.2
      unfold Body.insertCup
      split_ifs with h1
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        have e := frontCup_tensor_left (K := K) (Disc.term K d) (Body.term K r) X (n := n) (by rw [hdt]; exact h1)
        rw [hdt, hrt] at e
        simp only [Body.term, Body.front]
        exact .symm (.trans e (.tensor_left _ (.symm (Disc.term_insertCup d n X h.1 hpd))))
      · have hpr : Body.Placeable K r (n - (Disc.front K d).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        have e := frontCup_tensor_right (K := K) (Disc.term K d) (Body.term K r) X (n := n) (by rw [hdt]; omega)
        rw [hdt, hrt] at e
        simp only [Body.term, Body.front]
        exact .symm (.trans e (.tensor_right _ (.symm (Body.term_insertCup r _ X h.2 hpr))))
  | .leg w r, n, X, h, hp => by
      have hrt := (Body.term_typed K r h).2.2
      unfold Body.insertCup
      split_ifs with h1
      · have hn : n ≤ w.length := by rcases h1 with h' | h' <;> omega
        have e := frontCup_tensor_left (K := K) (.ident w) (Body.term K r) X (n := n) (by simpa [Term.tgt] using hn)
        simp only [Term.tgt, hrt] at e
        simp only [Body.term, Body.front, Disc.term]
        refine .symm (.trans e ?_)
        refine .trans (.tensor_left _ (.id_comp' _ (src_frontCup K n w X))) ?_
        unfold frontCup
        refine .trans (.tensor_assoc _ _ _) (.tensor_right _ (.tensor_assoc _ _ _))
      · have hpr : Body.Placeable K r (n - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        have e := frontCup_tensor_right (K := K) (.ident w) (Body.term K r) X (n := n) (by simp [Term.tgt]; omega)
        simp only [Term.tgt, hrt] at e
        simp only [Body.term, Body.front]
        exact .symm (.trans e (.tensor_right _ (.symm (Body.term_insertCup r _ X h hpr))))
end

end SymPlGH.Paper.Section14Composite
