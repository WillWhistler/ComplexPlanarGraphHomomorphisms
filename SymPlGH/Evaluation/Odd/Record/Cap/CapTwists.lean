module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts
public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# The twists of the caps of a cap system

Theorem 15.20 (each block density is an actual neutral state up to a scalar, on one of finitely many rays
independent of the size of the tree; a full noncrossing cup system on an interval is such a tree, and its density is
the product of the two-position densities), Lemma 15.24 (the letter type carries the selected piece, its block labels,
old slot, centre copy and reader point).

A cap coupon at position `l` of the current word, with label `g`, is a map twisted by `g`; its
loop through the letters before it carries the line of `R` past them and back, and acts on them by
the slot action `α_g` (Lemma 13.27; the loop identity of the cap step). So the cap closing a
pair of the original word acts on it after the slot actions of the earlier caps whose position
lies to the right of the pair. The block of a cap therefore lies on a ray determined by its
coupon, its labels, the pieces at its positions and the accumulated twist at each position.

* `capVerticesTw`: the caps of a cap system with the accumulated twist at each of their positions;
  the caps of a cap system are those of `capVertices` (`capVerticesTw_fst`).
* `capInputKeys`, `capBlockIndexTw`, `capBlockListTw`: the block index of a cap read from a finite
  table at its coupon, labels, and the piece with its twist at each input; the positions of the
  blocks are those of `capBlockList` (`capBlockListTw_positions`).
* `capPassers`, `capPassParity`, `capInputKeysP`, `capBlockListTwP`: for every cap input the caps whose slot
  lines passed it, the sum of their parities, and the keys (piece, twist, parity) of the inputs;
  `capVerticesTw_twist_passers`, `capTwist_eq_passers`: the passers of an input are exactly the caps whose
  labels multiply its twist.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The caps of a cap system with their twists**: `orig` the original positions of the letters
of the current word and `tw` the twist accumulated at each of them. A cap coupon at position `l`
with label `g` records the twists at the positions it closes, and multiplies the twists of the
letters before it by `g` on the left. -/
def capVerticesTw [Mul G] : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    List ℕ → List G → List (CapVertex S G × List G)
  | _, _, .comp (.tensor (.tensor (.id l) (.coupon k)) (.id _)) rest, ℓ, orig, tw =>
      (⟨k, [ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1.1, ℓ.2.1.2.1.2.1, ℓ.2.1.2.2, ℓ.2.1.2.1.2.2],
          (orig.drop l.length).take (S.input k).length⟩,
        (tw.drop l.length).take (S.input k).length) ::
        capVerticesTw rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length))
          ((tw.take l.length).map (ℓ.2.1.2.1.2.2 * ·) ++ tw.drop (l.length + (S.input k).length))
  | _, _, _, _, _, _ => []

/-- The caps of a cap step through a cast cap coupon, with their twists, beside `capVertices`. -/
theorem capVerticesTw_cap [Mul G] {l r v w' : List (Fin n)} (k : Fin S.coupons)
    (hk : S.output k = v) (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) (orig : List ℕ)
    (tw : List G) :
    ∃ (x : CapVertex S G) (g : G),
      capVerticesTw (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig tw =
        (x, (tw.drop l.length).take (S.input k).length) ::
          capVerticesTw rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length))
            ((tw.take l.length).map (g * ·) ++ tw.drop (l.length + (S.input k).length)) ∧
      capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig =
        x :: capVertices rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length)) := by
  subst hk
  exact ⟨_, _, rfl, rfl⟩

/-- The caps of `capVerticesTw` are those of `capVertices`. -/
theorem capVerticesTw_fst [Mul G] {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ) (tw : List G),
      (capVerticesTw c ℓ orig tw).map Prod.fst = capVertices c ℓ orig := by
  induction hc with
  | done => intro _ _ _; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig tw
    obtain ⟨x, g, h1, h2⟩ := capVerticesTw_cap k hk rest ℓ orig tw
    rw [h1, h2, List.map_cons, ih]

/-- The piece and the accumulated twist at the input `j` of a cap on a word of pieces `U`. -/
def capInputKeys {p : ℕ} (U : List (Fin p)) (x : CapVertex S G × List G) (j : ℕ) :
    Option (Fin p × G) :=
  (capInputPieces U x.1 j).bind fun a => (x.2[j]?).map fun h => (a, h)

/-- **The passers of the caps of a cap system**: `i` the index of the next cap and `pw` the passers recorded at
each letter of the current word. A cap coupon at position `l` records the passers at the positions it closes and
adds its own index to the passers of the letters before it (the letters whose twist it multiplies,
`capVerticesTw`). -/
def capPassers : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → ℕ → List (List ℕ) →
    List (List (List ℕ))
  | _, _, .comp (.tensor (.tensor (.id l) (.coupon k)) (.id _)) rest, ℓ, i, pw =>
      (pw.drop l.length).take (S.input k).length ::
        capPassers rest ℓ.2.2 (i + 1)
          ((pw.take l.length).map (· ++ [i]) ++ pw.drop (l.length + (S.input k).length))
  | _, _, _, _, _, _ => []

/-- The label of the coupon of the cap at index `k` of `cs` (`1` past the end): the last of its labels. -/
def capLabel [One G] (cs : List (CapVertex S G × List G)) (k : ℕ) : G :=
  (cs[k]?).elim 1 fun c => c.1.labels.getLastD 1

/-- **The accumulated parity of an input** (Section 15): the sum of the parities `ep` of the caps whose slot lines
passed the input `j` of the cap at index `i`, `ps` its passers. -/
def capPassParity (ep : ℕ → CapVertex S G × List G → ZMod 2) (cs : List (CapVertex S G × List G))
    (ps : List (List (List ℕ))) (i j : ℕ) : ZMod 2 :=
  (((ps.getD i []).getD j []).map fun k => (cs[k]?).elim 0 (ep k)).sum

/-- The piece, the accumulated twist and the accumulated parity at the input `j` of the cap at index `i`. -/
def capInputKeysP {p : ℕ} (ep : ℕ → CapVertex S G × List G → ZMod 2) (U : List (Fin p))
    (cs : List (CapVertex S G × List G)) (ps : List (List (List ℕ))) (i : ℕ) (x : CapVertex S G × List G)
    (j : ℕ) : Option (Fin p × G × ZMod 2) :=
  (capInputPieces U x.1 j).bind fun a => (x.2[j]?).map fun h => (a, h, capPassParity ep cs ps i j)

/-- **The blocks of a cap system with twists and the cap index**. -/
def capBlockListTwP [Monoid G] {m : ℕ} (blockIndexP : ℕ → CapVertex S G × List G → Fin m)
    {w : List (Fin n)} (c : Expr S w []) (ℓ : Expr.Labels G readers c) : List (Fin m × List ℕ) :=
  (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).mapIdx fun i x =>
    (blockIndexP i x, x.1.positions)

/-- **The block index of a cap** on a word of pieces, read from the finite table `blockCap` at the
cap's coupon, its labels, and the piece with its accumulated twist at each input (Section 15). -/
def capBlockIndexTw {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)
    {p m : ℕ}
    (blockCap : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
      (Fin (R.signature.input k).length → Option (Fin p × R.Perms)) → Fin m)
    (U : List (Fin p)) (x : CapVertex R.signature R.Perms × List R.Perms) : Fin m :=
  blockCap x.1.coupon (vertexLabelSix x.1.labels) fun j => capInputKeys U x j

/-- **The blocks of a cap system with twists**: for every cap its block index and the positions of
the original word it closes, the twists starting at `1`. -/
def capBlockListTw [Monoid G] {m : ℕ} (blockIndex : CapVertex S G × List G → Fin m)
    {w : List (Fin n)} (c : Expr S w []) (ℓ : Expr.Labels G readers c) : List (Fin m × List ℕ) :=
  (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).map fun x =>
    (blockIndex x, x.1.positions)

/-- The positions of the blocks with twists are those of `capBlockList`. -/
theorem capBlockListTw_snd [Monoid G] {m m' : ℕ} (blockIndex : CapVertex S G × List G → Fin m)
    (blockIndex' : CapVertex S G → Fin m') {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels G readers c) :
    (capBlockListTw blockIndex c ℓ).map Prod.snd = (capBlockList blockIndex' c ℓ).map Prod.snd := by
  simp only [capBlockListTw, capBlockList, List.map_map]
  rw [← capVerticesTw_fst hc ℓ (List.range w.length) (List.replicate w.length 1), List.map_map]
  rfl

/-- **The caps of a cap system partition its word**, for the blocks with twists. -/
theorem capBlockListTw_positions [Monoid G] {m : ℕ} (blockIndex : CapVertex S G × List G → Fin m)
    {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    (Overlap.positions (capBlockListTw blockIndex c ℓ)).Perm (List.range w.length) := by
  have h := capBlockList_positions (fun _ => (0 : Fin 1)) hc ℓ
  have flat : ∀ {α : Type} (L : List (α × List ℕ)), L.flatMap Prod.snd = (L.map Prod.snd).flatten :=
    fun L => by induction L <;> simp_all
  have e : Overlap.positions (capBlockListTw blockIndex c ℓ) =
      Overlap.positions (capBlockList (fun _ => (0 : Fin 1)) c ℓ) := by
    simp only [Overlap.positions]
    rw [flat, flat, capBlockListTw_snd blockIndex (fun _ => (0 : Fin 1)) hc ℓ]
  rw [e]; exact h

end SymPlGH.Evaluation.Odd.Record
