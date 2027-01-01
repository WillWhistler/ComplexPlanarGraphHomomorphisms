module

public import SymPlGH.Paper.Section14PlusDiscC1LegNums

/-!
# The items of a key of Rule 1 read off its code and the numbers of its legs (Lemma 14.50, in the proof of Lemma 14.36)

The legs of the arrangement of a code are juxtapositions of identities, and their labels, where they are consistent,
are all `1` (`lcn_idE_eq_one`, when the twists fix `1`). So the items of local labels with consistent legs, with their
holes erased, and the last leg are read off the code and the numbers of the front (`c1ItemsE`, `c1TailE`,
`c1Items_eq_itemsE`), and they read the numbers only at the positions of the legs (`c1ItemsE_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)
open PlanarCounting.Statement (ExactFieldPresentation)

section Ones

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

/-- **The labels `1` of a juxtaposition of identities.** -/
def oneLabId : (ws : List (List (Fin n))) → Expr.Labels G readers (idE S ws)
  | [] => (1 : G)
  | [_] => (1 : G)
  | _ :: _ :: ws => ((1 : G), (1 : G), oneLabId (_ :: ws))

theorem top_oneLabId : ∀ ws : List (List (Fin n)), Expr.top (idE S ws) (oneLabId (G := G) (readers := readers) ws) = 1
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

end Ones

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-- **Consistent labels of a juxtaposition of identities are the labels `1`**, when the twists fix `1`. -/
theorem lcn_idE_eq_one (hact1 : ∀ t, act t 1 = 1) : ∀ (ρ : H) (ws : List (List (Fin n)))
    (ℓ : Expr.Labels R.Perms readers (idE S ws)),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (idE S ws) ℓ → ℓ = oneLabId ws
  | _, [], _, h => h
  | _, [_], _, h => h
  | ρ, w :: w' :: ws, ℓ, h => by
      obtain ⟨h1, h2, h3⟩ := h
      have e1 : ℓ.2.1 = 1 := h1
      have e2 := lcn_idE_eq_one hact1 ρ (w' :: ws) ℓ.2.2 h2
      have e0 : ℓ.1 = 1 := by
        rw [h3, e1, e2, top_oneLabId]
        change (1 : R.Perms) * act _ 1 = 1
        rw [hact1, one_mul]
      exact Prod.ext e0 (Prod.ext e1 e2)

/-- **The items of a code at the numbers `f` of its front**, with their holes erased: the legs with the labels `1`. -/
def c1ItemsE : (l : List (ArrItem n)) → (t : List (List (Fin n))) → (ℕ → ∀ a, Fin (readers a)) → List 𝐈
  | [], _, _ => []
  | .hole u v _ _ :: l, t, f => .hole u (wordPerm T.σ v) 1 (fun _ => none) :: c1ItemsE l t (fun m => f (m + v.length))
  | .leg ws _ :: l, t, f => .leg ws (oneLabId ws) ⟨frontOfNums (idW ws) f, frontOfNums_letters _ _⟩ ::
      c1ItemsE l t (fun m => f (m + (idW ws).length))

/-- **The last leg of a code at the numbers `f` of its front**, with the labels `1`. -/
def c1TailE : (l : List (ArrItem n)) → (t : List (List (Fin n))) → (ℕ → ∀ a, Fin (readers a)) → 𝐓𝐥
  | [], t, f => ⟨t, oneLabId t, ⟨frontOfNums (idW t) f, frontOfNums_letters _ _⟩⟩
  | .hole _ v _ _ :: l, t, f => c1TailE l t (fun m => f (m + v.length))
  | .leg ws _ :: l, t, f => c1TailE l t (fun m => f (m + (idW ws).length))

omit [Group H] in
theorem frontOfNums_append_shift : ∀ (v v' : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    frontOfNums (v ++ v') f = frontOfNums v f ++ frontOfNums v' (fun m => f (m + v.length))
  | [], _, _ => rfl
  | a :: w, v', f => by
      change (⟨a, f 0 a⟩ :: frontOfNums (w ++ v') (fun k => f (k + 1)) : TSel readers) =
        ⟨a, f 0 a⟩ :: (frontOfNums w (fun k => f (k + 1)) ++ frontOfNums v' _)
      rw [frontOfNums_append_shift w v' (fun k => f (k + 1))]
      simp only [List.length_cons, Nat.add_assoc]

omit [Group H] in
theorem length_frontOfNums : ∀ (v : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)), (frontOfNums v f).length = v.length
  | [], _ => rfl
  | _ :: w, f => by
      change (frontOfNums w _).length + 1 = _
      rw [length_frontOfNums w]
      rfl

/-- **The items of local labels of a code with consistent legs, with their holes erased, and the last leg are read off
the code and the numbers of the front**, when the twists fix `1`. -/
theorem c1Items_eq_itemsE (hact1 : ∀ t, act t 1 = 1) : ∀ (ρ : H) (l : List (ArrItem n)) (t : List (List (Fin n)))
    (X : (decodeArr S l t).2.2.Local readers R.Perms) (f : ℕ → ∀ a, Fin (readers a)),
    c1LegsAgree laws T mat A act ρ (decodeArr S l t).2.2 X →
    (decodeArr S l t).2.2.tsel X = frontOfNums (decodeArr S l t).2.1 f →
      eraseHoles (c1RItems (M := M) T hreaders ρ l t X) = c1ItemsE T l t f ∧ c1RTailOf l t X = c1TailE l t f
  | ρ, [], t, X, f, hl, ht => by
      have e1 : X.1 = oneLabId t := lcn_idE_eq_one T mat A act hact1 ρ t X.1 hl
      have e2 : X.2.1 = frontOfNums (idW t) f := ht
      refine ⟨rfl, ?_⟩
      change (⟨t, X.1, X.2⟩ : 𝐓𝐥) = ⟨t, oneLabId t, ⟨frontOfNums (idW t) f, frontOfNums_letters _ _⟩⟩
      rw [e1]
      exact congrArg (fun x => (⟨t, oneLabId t, x⟩ : 𝐓𝐥)) (Subtype.ext e2)
  | ρ, .hole u v _ _ :: l, t, X, f, hl, ht => by
      have ht' : X.2.1.2.1 ++ (decodeArr S l t).2.2.tsel X.2.2 =
          frontOfNums v f ++ frontOfNums (decodeArr S l t).2.1 (fun m => f (m + v.length)) := by
        rw [← frontOfNums_append_shift]
        exact ht
      have hlen : X.2.1.2.1.length = (frontOfNums v f).length := by
        rw [length_frontOfNums]
        have h := congrArg List.length X.2.1.2.2
        simpa [TSel.letters] using h
      obtain ⟨-, h2⟩ := List.append_inj ht' hlen
      obtain ⟨ih1, ih2⟩ := c1Items_eq_itemsE hact1 ρ l t X.2.2 (fun m => f (m + v.length)) hl.2 h2
      refine ⟨?_, ih2⟩
      unfold eraseHoles at ih1 ⊢
      simp only [c1RItems, setHolesF, c1ItemsE]
      rw [setHolesF_const_shift (M := M) _ 1 0, ih1]
  | ρ, .leg ws _ :: l, t, X, f, hl, ht => by
      have ht' : X.2.1.2.1 ++ (decodeArr S l t).2.2.tsel X.2.2 =
          frontOfNums (idW ws) f ++ frontOfNums (decodeArr S l t).2.1 (fun m => f (m + (idW ws).length)) := by
        rw [← frontOfNums_append_shift]
        exact ht
      have hlen : X.2.1.2.1.length = (frontOfNums (idW ws) f).length := by
        rw [length_frontOfNums]
        have h := congrArg List.length X.2.1.2.2
        simpa [TSel.letters] using h
      obtain ⟨h1, h2⟩ := List.append_inj ht' hlen
      obtain ⟨ih1, ih2⟩ := c1Items_eq_itemsE hact1 ρ l t X.2.2 (fun m => f (m + (idW ws).length)) hl.2 h2
      have e1 : X.2.1.1 = oneLabId ws := lcn_idE_eq_one T mat A act hact1 _ ws X.2.1.1 hl.1
      refine ⟨?_, ih2⟩
      unfold eraseHoles at ih1 ⊢
      simp only [c1RItems, setHolesF, c1ItemsE]
      rw [ih1, e1]
      congr 2
      exact Subtype.ext h1

/-- **The positions of the legs of a code in its front.** -/
def c1LegPosE : (l : List (ArrItem n)) → (t : List (List (Fin n))) → List ℕ
  | [], t => List.range (idW t).length
  | .hole _ v _ _ :: l, t => (c1LegPosE l t).map (· + v.length)
  | .leg ws _ :: l, t => List.range (idW ws).length ++ (c1LegPosE l t).map (· + (idW ws).length)

/-- **The items of a code read the numbers only at the positions of its legs.** -/
theorem c1ItemsE_congr : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))) (f f' : ℕ → ∀ a, Fin (readers a)),
    (∀ m ∈ c1LegPosE l t, f m = f' m) → c1ItemsE (M := M) (S := S) T l t f = c1ItemsE T l t f' ∧
      c1TailE (R := R) (S := S) l t f = c1TailE l t f'
  | [], t, f, f', h => by
      refine ⟨rfl, ?_⟩
      change (⟨t, oneLabId t, ⟨frontOfNums (idW t) f, _⟩⟩ : 𝐓𝐥) = ⟨t, oneLabId t, ⟨frontOfNums (idW t) f', _⟩⟩
      exact congrArg (fun x => (⟨t, oneLabId t, x⟩ : 𝐓𝐥))
        (Subtype.ext (frontOfNums_congr_pos (idW t) f f' fun m hm => h m (List.mem_range.mpr hm)))
  | .hole u v _ _ :: l, t, f, f', h => by
      obtain ⟨i1, i2⟩ := c1ItemsE_congr l t (fun m => f (m + v.length)) (fun m => f' (m + v.length))
        fun m hm => h (m + v.length) (List.mem_map.mpr ⟨m, hm, rfl⟩)
      exact ⟨congrArg (_ :: ·) i1, i2⟩
  | .leg ws _ :: l, t, f, f', h => by
      obtain ⟨i1, i2⟩ := c1ItemsE_congr l t (fun m => f (m + (idW ws).length)) (fun m => f' (m + (idW ws).length))
        fun m hm => h (m + (idW ws).length) (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
      have e := frontOfNums_congr_pos (idW ws) f f' fun m hm => h m (List.mem_append_left _ (List.mem_range.mpr hm))
      refine ⟨?_, i2⟩
      change C1RItem.leg ws (oneLabId ws) ⟨frontOfNums (idW ws) f, _⟩ :: c1ItemsE T l t _ =
        C1RItem.leg ws (oneLabId ws) ⟨frontOfNums (idW ws) f', _⟩ :: c1ItemsE T l t _
      rw [i1]
      congr 2
      exact Subtype.ext e

/-- The consistency of the legs read along an equality of arrangements. -/
theorem c1LegsAgree_cast (ρ : H) {p q : Σ u v : List (Fin n), C1Front S u v} (h : p = q)
    (lab : p.2.2.Local readers R.Perms) :
    c1LegsAgree laws T mat A act ρ q.2.2
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers R.Perms) h) lab) ↔
      c1LegsAgree laws T mat A act ρ p.2.2 lab := by
  subst h
  exact Iff.rfl

omit [Group H] in
/-- The numbers of local labels read along an equality of arrangements. -/
theorem tsel_cast {G : Type} {p q : Σ u v : List (Fin n), C1Front S u v} (h : p = q) (lab : p.2.2.Local readers G) :
    q.2.2.tsel (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers G) h) lab) =
      p.2.2.tsel lab := by
  subst h
  rfl

variable {W A' : Type}

variable (laws) in
/-- **The legs of a body at consistent labels**: every leg of the body, and the end of the body (or where the expression
is no tensor product), at consistent labels, each at its lift. -/
def legsLCN : H → Body W A' → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop
  | ρ, .disc _ r, _, _, .tensor _ e₂, μ => legsLCN ρ r e₂ μ.2.2
  | ρ, .leg _ r, _, _, .tensor (v' := v') e₁ e₂, μ =>
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ v' ρ) e₁ μ.2.1 ∧
        legsLCN ρ r e₂ μ.2.2
  | ρ, _, _, _, e, μ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ

/-- **The legs of the arrangement of a body are consistent** at labels whose legs are consistent. -/
theorem c1LegsAgree_c1LocalOf : ∀ (ρ : H) (b : Body W A') {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) (tw : TSel readers) (h : tw.letters = v),
    legsLCN laws T mat A act ρ b e μ → c1LegsAgree laws T mat A act ρ (c1FrontOf b e) (c1LocalOf b e μ tw h)
  | _, .nil, _, _, _, _, _, _, hl => hl
  | ρ, .disc _ r, _, _, .tensor _ e₂, μ, _, _, hl => ⟨trivial, c1LegsAgree_c1LocalOf ρ r e₂ μ.2.2 _ _ hl⟩
  | _, .disc _ _, _, _, .coupon _, _, _, _, hl => hl
  | _, .disc _ _, _, _, .id _, _, _, _, hl => hl
  | _, .disc _ _, _, _, .read _, _, _, _, hl => hl
  | _, .disc _ _, _, _, .comp _ _, _, _, _, hl => hl
  | ρ, .leg _ r, _, _, .tensor _ e₂, μ, _, _, hl => ⟨hl.1, c1LegsAgree_c1LocalOf ρ r e₂ μ.2.2 _ _ hl.2⟩
  | _, .leg _ _, _, _, .coupon _, _, _, _, hl => hl
  | _, .leg _ _, _, _, .id _, _, _, _, hl => hl
  | _, .leg _ _, _, _, .read _, _, _, _, hl => hl
  | _, .leg _ _, _, _, .comp _ _, _, _, _, hl => hl

variable (hw : Disc W A' → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n)) (b : Body W A')
  {u w v : List (Fin n)} (eΛ : Expr S u w) (eb : Expr S w v) {a : ArrCode n} (harr : arrOf hw lw b eb = some a)

/-- **The items of a key of Rule 1 are read off its code and the numbers of its legs** (the legs at consistent labels,
the twists fixing `1`): the items with their holes erased and the last leg at the local labels `c1KeyLab` are
`c1ItemsE` and `c1TailE` at numbers agreeing with the numbers of the front at the positions of the legs. -/
theorem c1KeyItems_eq_itemsE (hact1 : ∀ t, act t 1 = 1) (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.comp eΛ eb))
    (f : ℕ → ∀ a, Fin (readers a)) (hl : legsLCN laws T mat A act ρ b eb μ.2.2) (g : ℕ → ∀ a, Fin (readers a))
    (hfg : ∀ m ∈ c1LegPosE a.1 a.2, f m = g m) :
    eraseHoles (c1RItems (M := M) T hreaders ρ a.1 a.2
        (c1KeyLab hw lw b eΛ eb harr μ (frontOfNums v f) (frontOfNums_letters _ _))) = c1ItemsE T a.1 a.2 g ∧
      c1RTailOf a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) =
        c1TailE a.1 a.2 g := by
  have hsrc := arrOf_decode hw lw b eb harr
  have hv : (decodeArr S a.1 a.2).2.1 = v := congrArg (fun p => p.2.1) hsrc
  have hla : c1LegsAgree laws T mat A act ρ (decodeArr S a.1 a.2).2.2
      (c1KeyLab hw lw b eΛ eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) :=
    (c1LegsAgree_cast T mat A act ρ hsrc.symm _).mpr (c1LegsAgree_c1LocalOf T mat A act ρ b eb μ.2.2 _ _ hl)
  have hts : (decodeArr S a.1 a.2).2.2.tsel
      (c1KeyLab hw lw b eΛ eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) =
        frontOfNums (decodeArr S a.1 a.2).2.1 f := by
    exact ((tsel_cast hsrc.symm _).trans (tsel_c1LocalOf b eb μ.2.2 _ _)).trans (by rw [hv])
  obtain ⟨e1, e2⟩ := c1Items_eq_itemsE T mat A hreaders act hact1 ρ a.1 a.2 _ f hla hts
  obtain ⟨c1, c2⟩ := c1ItemsE_congr (M := M) (S := S) T a.1 a.2 f g hfg
  exact ⟨e1.trans c1, e2.trans c2⟩

end Lifted

end SymPlGH.Paper.Section14Record
