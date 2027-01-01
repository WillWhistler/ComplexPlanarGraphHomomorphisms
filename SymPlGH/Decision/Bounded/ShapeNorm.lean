module

public import SymPlGH.Decision.Bounded.Enum
public import SymPlGH.Decision.Compile.Bal.ProgTop

/-!
# Size bounds of shapes from integer parameters

Theorem 45.2: the size of a certificate is bounded from the sizes, index sets, words, incidences,
integer parameters and finite lists it specifies. For any code type, `tyMax τ x` is the largest natural
number or list length occurring in `x`, and `tyNorm τ x ≤ tyBound τ (tyMax τ x)` (`tyNorm_le_tyBound`). For
a shape the literal entries (computed from the code) and the further identities are measured separately:
`Shape.Within s p` says that every natural number and list length of `s` outside them is at most `p.bound`,
every literal entry list has size at most `p.lits`, and the further identities have size at most `p.extra`;
then `tyNorm s ≤ shapeNorm p` (`tyNorm_le_shapeNorm`).
-/

@[expose] public section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- The largest natural number, absolute value of an integer or list length occurring in a value. -/
def tyMax : (τ : Ty) → τ.denote → ℕ
  | .nat, n => n
  | .bool, _ => 0
  | .int, z => z.natAbs
  | .unit, _ => 0
  | .prod a b, x => max (tyMax a x.1) (tyMax b x.2)
  | .list a, l => max l.length ((l.map (tyMax a)).foldr max 0)
  | .option a, o => o.elim 0 (tyMax a)

/-- A bound on the size of a value all of whose numbers and list lengths are at most `B`. -/
def tyBound : (τ : Ty) → ℕ → ℕ
  | .nat, B => B
  | .bool, _ => 0
  | .int, B => B
  | .unit, _ => 0
  | .prod a b, B => tyBound a B + tyBound b B
  | .list a, B => B * (tyBound a B + 1)
  | .option a, B => tyBound a B + 1

/-- Every member of a list of naturals is at most the maximum of the list. -/
theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- If `f y ≤ c` on every member of a list, the sum of the values is at most `l.length * c`. -/
theorem sum_map_le {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ l : List α, (∀ y ∈ l, f y ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | y :: l, h => by
    have := sum_map_le f c l fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith
/-- The size bound `tyBound τ B` of a code type is monotone in `B`. -/
theorem tyBound_mono : ∀ (τ : Ty) {B B' : ℕ}, B ≤ B' → tyBound τ B ≤ tyBound τ B'
  | .nat, _, _, h => h
  | .bool, _, _, _ => le_rfl
  | .int, _, _, h => h
  | .unit, _, _, _ => le_rfl
  | .prod a b, _, _, h => Nat.add_le_add (tyBound_mono a h) (tyBound_mono b h)
  | .list a, _, _, h => Nat.mul_le_mul h (Nat.succ_le_succ (tyBound_mono a h))
  | .option a, _, _, h => Nat.succ_le_succ (tyBound_mono a h)


/-- **Sizes from numbers and lengths.** -/
theorem tyNorm_le_tyBound : ∀ (τ : Ty) (x : τ.denote) {B : ℕ}, tyMax τ x ≤ B → tyNorm τ x ≤ tyBound τ B
  | .nat, _, _, h => h
  | .bool, _, _, _ => le_rfl
  | .int, _, _, h => h
  | .unit, _, _, _ => le_rfl
  | .prod a b, x, _, h => by
    simp only [tyMax, max_le_iff] at h
    exact Nat.add_le_add (tyNorm_le_tyBound a x.1 h.1) (tyNorm_le_tyBound b x.2 h.2)
  | .list a, l, B, h => by
    simp only [tyMax, max_le_iff] at h
    show ((l : List a.denote).map fun y => tyNorm a y + 1).sum ≤ B * (tyBound a B + 1)
    have hl := sum_map_le (fun y => tyNorm a y + 1) (tyBound a B + 1) l fun y hy =>
      Nat.succ_le_succ (tyNorm_le_tyBound a y
        ((le_foldr_max (List.mem_map.2 ⟨y, hy, rfl⟩)).trans h.2))
    exact hl.trans (Nat.mul_le_mul_right _ h.1)
  | .option a, o, B, h => by
    rcases (o : Option a.denote) with _ | y
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (tyNorm_le_tyBound a y h)

/-- For every code type, the size bound `tyBound τ` is primitive recursive. -/
theorem tyBound_primrec : ∀ τ : Ty, Primrec (tyBound τ)
  | .nat => Primrec.id
  | .bool => Primrec.const 0
  | .int => Primrec.id
  | .unit => Primrec.const 0
  | .prod a b => Primrec.nat_add.comp (tyBound_primrec a) (tyBound_primrec b)
  | .list a => Primrec.nat_mul.comp Primrec.id (Primrec.succ.comp (tyBound_primrec a))
  | .option a => Primrec.succ.comp (tyBound_primrec a)

/-! ### Shapes -/

/-- The shape without its literal entries and further identities. -/
def _root_.SymPlGH.Decision.Compile.Bal.Shape.strip (s : Shape) : Shape :=
  (s.1, s.2.1, s.2.2.1.map (fun t => (t.1, t.2.1, none)), s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
    s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, [],
    s.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2)

/-- Integer parameters bounding a shape. -/
structure ShapeParams where
  /-- Every natural number and list length of the shape outside the literal entries and the further
  identities. -/
  bound : ℕ
  /-- The size of every literal entry list. -/
  lits : ℕ
  /-- The size of the further identities. -/
  extra : ℕ

/-- **The shape is bounded by the parameters.** -/
def _root_.SymPlGH.Decision.Compile.Bal.Shape.Within (s : Shape) (p : ShapeParams) : Prop :=
  tyMax Prog.shapeT (Shape.strip s) ≤ p.bound ∧
    (∀ t ∈ s.2.2.1, ∀ l, t.2.2 = some l → tyNorm (.list (.list Prog.numT)) l ≤ p.lits) ∧
    tyNorm (.list Prog.extraT) s.extra ≤ p.extra

/-- **The size bound of a shape from its parameters.** -/
def shapeNorm (p : ShapeParams) : ℕ := tyBound Prog.shapeT p.bound + p.bound * (p.lits + 1) + p.extra
/-- The shape norm bound is monotone in all parameters. -/
theorem shapeNorm_mono {p q : ShapeParams} (hb : p.bound ≤ q.bound) (hl : p.lits ≤ q.lits)
    (he : p.extra ≤ q.extra) : shapeNorm p ≤ shapeNorm q := by
  unfold shapeNorm
  have := tyBound_mono Prog.shapeT hb
  have := Nat.mul_le_mul hb (Nat.add_le_add_right hl 1)
  omega


/-- The shape norm bound `shapeNorm` is computable from its three integer parameters. -/
theorem shapeNorm_computable : Computable fun x : ℕ × ℕ × ℕ => shapeNorm ⟨x.1, x.2.1, x.2.2⟩ := by
  unfold shapeNorm
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp ((tyBound_primrec Prog.shapeT).comp Primrec.fst)
    (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
    (Primrec.snd.comp Primrec.snd)).to_comp

/-- The empty list has norm zero. -/
theorem tyNorm_nil (a : Ty) : tyNorm (.list a) ([] : List a.denote) = 0 := rfl

/-- The norm of `x :: l` is the norm of `x` plus one plus the norm of `l`. -/
theorem tyNorm_cons (a : Ty) (x : a.denote) (l : List a.denote) :
    tyNorm (.list a) (x :: l) = tyNorm a x + 1 + tyNorm (.list a) l := by
  show ((x :: l).map fun y => tyNorm a y + 1).sum = _
  rw [List.map_cons, List.sum_cons]
  rfl

/-- The norm of a slot is the sum of its dimensions and the norm of its literal entries. -/
theorem tyNorm_slot (r c : ℕ) (o : Option (List (List NumC))) :
    tyNorm Prog.slotT (r, c, o) = r + (c + tyNorm (.option (.list (.list Prog.numT))) o) := rfl

/-- If every literal list of a slot list has norm at most `L`, the norm of the slot list is at most
    the norm of the list with its literals removed plus `L + 1` per slot. -/
theorem slots_norm_le (m : List (ℕ × ℕ × Option (List (List NumC)))) {L : ℕ}
    (hm : ∀ t ∈ m, ∀ l, t.2.2 = some l → tyNorm (.list (.list Prog.numT)) l ≤ L) :
    tyNorm (.list Prog.slotT) m ≤
      tyNorm (.list Prog.slotT) (m.map fun t => (t.1, t.2.1, none)) + m.length * (L + 1) := by
  induction m with
  | nil => exact Nat.zero_le _
  | cons t m ih =>
    have ih' := ih fun t' ht' => hm t' (List.mem_cons_of_mem _ ht')
    have ht : tyNorm (.option (.list (.list Prog.numT))) t.2.2 ≤ L + 1 := by
      rcases h : t.2.2 with _ | l
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (hm t (List.mem_cons_self ..) l h)
    obtain ⟨r, c, o⟩ := t
    rw [List.map_cons, tyNorm_cons, tyNorm_cons, tyNorm_slot, tyNorm_slot, List.length_cons]
    have h0 : tyNorm (.option (.list (.list Prog.numT))) (none : Option (List (List NumC))) = 0 := rfl
    rw [h0]
    simp only at ht
    nlinarith

/-- The size of a shape, component by component. -/
theorem tyNorm_shape (s : Shape) : tyNorm Prog.shapeT s = tyNorm (.list .nat) s.1 + (tyNorm .nat s.2.1 + (tyNorm (.list Prog.slotT) s.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.1 + (tyNorm (.list Prog.bmT) s.2.2.2.2.2.1 + (tyNorm (.list (.list (.list Prog.eblT))) s.2.2.2.2.2.2.1 + (tyNorm (.list Prog.genT) s.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.genT) s.2.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.queryT) s.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.extraT) s.2.2.2.2.2.2.2.2.2.2.1 + (tyNorm .nat s.2.2.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))) := rfl

/-- The norm of a stripped shape is the sum of the norms of its components. -/
theorem tyNorm_strip (s : Shape) : tyNorm Prog.shapeT (Shape.strip s) = tyNorm (.list .nat) s.1 + (tyNorm .nat s.2.1 + (tyNorm (.list Prog.slotT) (s.2.2.1.map fun t => (t.1, t.2.1, none)) + (tyNorm (.list (.list .nat)) s.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.1 + (tyNorm (.list Prog.bmT) s.2.2.2.2.2.1 + (tyNorm (.list (.list (.list Prog.eblT))) s.2.2.2.2.2.2.1 + (tyNorm (.list Prog.genT) s.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.genT) s.2.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.queryT) s.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list Prog.extraT) ([] : List (List MTok × List MTok)) + (tyNorm .nat s.2.2.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.2.2.2.2.2.2.2.2.1 + (tyNorm (.list (.list .nat)) s.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))) := rfl

/-- The largest number in the first component of a pair is at most that of the pair. -/
theorem le_tyMax_fst (a b : Ty) (x : (Ty.prod a b).denote) : tyMax a x.1 ≤ tyMax (.prod a b) x := le_max_left _ _

/-- The largest number in the second component of a pair is at most that of the pair. -/
theorem le_tyMax_snd (a b : Ty) (x : (Ty.prod a b).denote) : tyMax b x.2 ≤ tyMax (.prod a b) x := le_max_right _ _

/-- The length of a list is at most the largest number or length occurring in it. -/
theorem length_le_tyMax (a : Ty) (l : List a.denote) : l.length ≤ tyMax (.list a) l := le_max_left _ _

/-- The components of a shape after its literal slots. -/
abbrev restT : Ty :=
  .prod (.list (.list .nat)) (.prod (.list (.list .nat)) (.prod (.list Prog.bmT)
    (.prod (.list (.list (.list Prog.eblT))) (.prod (.list Prog.genT) (.prod (.list Prog.genT)
      (.prod (.list Prog.queryT) (.prod (.list Prog.extraT) (.prod .nat
        (.prod (.list (.list .nat)) (.list (.list .nat)))))))))))

/-- The number of slots of a shape is at most the largest number or length occurring in the shape. -/
theorem length_slots_le_tyMax (x : Shape) : x.2.2.1.length ≤ tyMax Prog.shapeT x := by
  have h1 := length_le_tyMax Prog.slotT x.2.2.1
  have h2 := le_tyMax_fst (.list Prog.slotT) restT x.2.2
  have h3 := le_tyMax_snd .nat (.prod (.list Prog.slotT) restT) x.2
  have h4 := le_tyMax_snd (.list .nat) (.prod .nat (.prod (.list Prog.slotT) restT)) x
  exact h1.trans (h2.trans (h3.trans h4))

/-- **A shape within the parameters has size at most `shapeNorm`.** -/
theorem tyNorm_le_shapeNorm {s : Shape} {p : ShapeParams} (h : s.Within p) :
    tyNorm Prog.shapeT s ≤ shapeNorm p := by
  obtain ⟨hb, hl, he⟩ := h
  have hstrip := tyNorm_le_tyBound Prog.shapeT (Shape.strip s) hb
  have hlen : s.2.2.1.length ≤ p.bound := by
    have h1 := length_slots_le_tyMax (Shape.strip s)
    have e : ((Shape.strip s).2.2.1).length = s.2.2.1.length := List.length_map _
    omega
  have hm := slots_norm_le s.2.2.1 hl
  have hm' : s.2.2.1.length * (p.lits + 1) ≤ p.bound * (p.lits + 1) := Nat.mul_le_mul_right _ hlen
  have he' : tyNorm (.list Prog.extraT) s.2.2.2.2.2.2.2.2.2.2.1 ≤ p.extra := he
  rw [tyNorm_strip] at hstrip
  rw [tyNorm_shape]
  unfold shapeNorm
  rw [tyNorm_nil] at hstrip
  omega

end SymPlGH.Decision.Bounded
