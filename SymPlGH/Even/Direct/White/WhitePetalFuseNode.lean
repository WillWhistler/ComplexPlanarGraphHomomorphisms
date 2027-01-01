module

public import SymPlGH.Even.Direct.White.WhitePetalFuseTriples

/-!
# The nodes of the fusion in the normal form

See Section 14. A node of the fusion of a disk is a row of ports
together with a map `J` from the words of its two factors `B`, `A` to the word of the row, the two factors and a scale
(`NFPay`). It stands for the function `V` of the assignments of the ribbons when `J` is natural for both strands and
`V` is the scale times `J` fed by the vacua of the factors, read at the colours of the row (`ReplayTable.NFRep`). The
ports of the row are read at addresses whose words are the port words, and every port word may be crossed by a vacuum
(`ReplayTable.PortsFit`).

Rotating the first port of a node to the end moves its vacua across the dual of the port word by the inverse
transports and keeps the represented function, the scale divided by the scales of the transports
(`ReplayTable.NFRep.rot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The payload of a node of the fusion**: the map from the words of the factors to the word of the row, the two
factors and the scale. -/
structure NFPay (K : Type) where
  map : Expr
  fb : Option ℕ
  fa : Option ℕ
  scale : K

section Fed

variable {K : Type} [CommRing K] {dim : ℕ → ℕ}

/-- The fed state depends on the state only through its values at the valid assignments of `U`. -/
theorem fedState_congr_state {U : Word} (G : List ℕ → List ℕ → K) {v w : List ℕ → K}
    (same : ∀ x, Valid dim U x → v x = w x) (y : List ℕ) : fedState dim U G v y = fedState dim U G w y :=
  sumOver_congr dim U fun x vx => by rw [same x vx]

/-- **A composite with a feeding map**: the outer map fed by the fed state. -/
theorem fedState_comp_feeds {U W : Word} {G₁ G₂ : List ℕ → List ℕ → K} {v w : List ℕ → K} {c : K}
    (feed : FeedsVacua dim U W G₁ v w c) (y : List ℕ) :
    fedState dim U (fun o i => sumOver dim W (fun m => G₂ o m * G₁ m i)) v y = c * fedState dim W G₂ w y := by
  unfold fedState
  calc sumOver dim U (fun i => sumOver dim W (fun m => G₂ y m * G₁ m i) * v i)
      = sumOver dim W (fun m => G₂ y m * sumOver dim U (fun i => G₁ m i * v i)) := by
        rw [show (fun i => sumOver dim W (fun m => G₂ y m * G₁ m i) * v i) =
            fun i => sumOver dim W (fun m => G₂ y m * (G₁ m i * v i)) from
          funext fun i => by rw [← fuseSum_mul_right]; exact sumOver_congr dim W fun m _ => by ring]
        rw [sumOver_comm]
        exact sumOver_congr dim W fun m _ => by rw [sumOver_mul_left]
    _ = sumOver dim W (fun m => G₂ y m * (c * w m)) := sumOver_congr dim W fun m vm => by rw [feed m vm]
    _ = c * sumOver dim W (fun m => G₂ y m * w m) := by
        rw [← sumOver_mul_left]; exact sumOver_congr dim W fun m _ => by ring

end Fed

/-- **The ports of the ribbons `es` fit the addresses `pa`**: the word at the address of a port is the port word, and
it may be crossed by a vacuum. -/
structure PortsFit (ws : WordProgram) (cross : List ℕ) (pa : ℕ × Bool → ℕ) (word : ℕ → Word) (es : List ℕ) : Prop where
  word : ∀ e ∈ es, ∀ b, ws.word (pa (e,b)) = portWord word (e,b)
  cross : ∀ e ∈ es, ∀ b, pa (e,b) ∈ cross

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **A node of the fusion represents a function** of the assignments of the ribbons (Section 14): its map is
natural for both strands from the words of its factors to the word of its row, the factors are of their shores, on
assignments valid on the row the function is the scale times the map fed by the vacua, read at the colours of the row,
and every coupon of the map is a coupon of the nodes (`S`) or one the fusion writes. -/
def NFRep (ws : WordProgram) (pa : ℕ × Bool → ℕ) (word : ℕ → Word) (S : ℕ × ℕ × ℕ → Prop) (row : List (ℕ × Bool))
    (pay : NFPay K) (V : (ℕ → List ℕ) → K) : Prop :=
  ∃ G, pay.map.NDen T.alphabet ws T.strandPasses (X.vacW pay.fb ++ X.vacW pay.fa) ((row.map pa).flatMap ws.word) G ∧
    T.FactorOK true pay.fb ∧ T.FactorOK false pay.fa ∧
    (∀ col : ℕ → List ℕ, (∀ p ∈ row, Valid T.alphabet.dim (word p.1) (col p.1)) →
      V col = pay.scale * fedState T.alphabet.dim (X.vacW pay.fb ++ X.vacW pay.fa) G (X.vlistS [pay.fb,pay.fa])
        (row.flatMap (portColour col))) ∧
    TriplesIn (fun c => S c ∨ X.FuseAtom ws c) pay.map

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The addresses of the word of a factor. -/
def vacAddrs (F : FuseAddrs) : Option ℕ → List ℕ
  | none => []
  | some ω => [F.letter (X.vacLetter ω) true]

/-- The words of the vacuum addresses of a correct factor are its vacuum word. -/
theorem vacAddrs_words {F : FuseAddrs} {ws : WordProgram} {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) : (X.vacAddrs F o).flatMap ws.word = X.vacW o := by
  cases o with
  | none => rfl
  | some ω => simp [vacAddrs,vacW,fits.letter s ω (h ω rfl) true]

variable (F : FuseAddrs) (ws : WordProgram) (pa : ℕ × Bool → ℕ)

/-- **The rotation of the first port of a node to the end** (Section 14): the snake of the port word with the
transport of the two factors across the dual port word. -/
def rotPay (p : ℕ × Bool) (rest : List (ℕ × Bool)) (pay : NFPay K) : NFPay K where
  map := rotPastE F.e₀ (pa p) (pa (p.1,!p.2))
    (X.vacAddrs F (X.crossF (ws.word (pa (p.1,!p.2))) pay.fb) ++ X.vacAddrs F (X.crossF (ws.word (pa (p.1,!p.2))) pay.fa))
    (rest.map pa) (X.pairTransE F ws (pa (p.1,!p.2)) pay.fb pay.fa) pay.map
  fb := X.crossF (ws.word (pa (p.1,!p.2))) pay.fb
  fa := X.crossF (ws.word (pa (p.1,!p.2))) pay.fa
  scale := pay.scale *
    (X.tauScale (ws.word (pa (p.1,!p.2))) pay.fb * X.tauScale (ws.word (pa (p.1,!p.2))) pay.fa)⁻¹

/-- The state of a map fed by the vacua of two factors, with their juxtaposed states. -/
theorem fedState_vlistS_pair (a b : Option ℕ) (G : List ℕ → List ℕ → K) (y : List ℕ) :
    fedState T.alphabet.dim (X.vacW a ++ X.vacW b) G (X.vlistS [a,b]) y =
      fedState T.alphabet.dim (X.vacW a ++ X.vacW b) G
        (fun x => X.vacS a (x.take (X.vacW a).length) * X.vacS b (x.drop (X.vacW a).length)) y :=
  fedState_congr_state G (fun _ vx => X.vlistS_pair vx) y

/-- The crossing scale is nonzero. -/
theorem tauScale_ne_zero (Xw : Word) (o : Option ℕ) : X.tauScale Xw o ≠ 0 := by
  cases o with
  | none => exact one_ne_zero
  | some ω =>
    simp only [tauScale]
    split
    · exact one_ne_zero
    · exact Units.ne_zero _

variable {F ws pa}

/-- The word read at the other end of a ribbon is the dual of the word read at a port. -/
theorem portWord_flip (word : ℕ → Word) (q : ℕ × Bool) :
    portWord word (q.1,!q.2) = WordNode.dualWord (portWord word q) := by
  obtain ⟨e,b⟩ := q
  cases b <;> simp [portWord,dualWord_dualWord]

/-- **Rotating the first port of a node to the end keeps the represented function** (Section 14). -/
theorem NFRep.rot {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) {p : ℕ × Bool} {rest : List (ℕ × Bool)}
    (hrow : ∀ q ∈ p :: rest, q.1 ∈ es)
    {pay : NFPay K} {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S (p :: rest) pay V) :
    T.NFRep X ws pa word S (rest ++ [p]) (X.rotPay F ws pa p rest pay) V := by
  obtain ⟨G,hJ,hb,ha,hV,hTr⟩ := h
  have hp : p.1 ∈ es := hrow p List.mem_cons_self
  have hxc : pa (p.1,!p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  have hpc : pa p ∈ cross := pf.cross p.1 hp p.2
  obtain ⟨oldX,basedX⟩ := fits.crossOld _ hxc
  have oldP := (fits.crossOld _ hpc).1
  have wP : ws.word (pa p) = portWord word p := pf.word p.1 hp p.2
  have dual : ws.word (pa (p.1,!p.2)) = WordNode.dualWord (ws.word (pa p)) := by
    rw [pf.word p.1 hp (!p.2),wP]; exact portWord_flip word p
  have hb' := X.factorOK_crossF hb oldX basedX
  have ha' := X.factorOK_crossF ha oldX basedX
  have hJ' := hJ.cast rfl (show ((p :: rest).map pa).flatMap ws.word = ws.word (pa p) ++ (rest.map pa).flatMap ws.word
    by simp)
  have hT := (X.ndn_pairTransE fits hxc hb ha).cast
    (U' := (X.vacAddrs F (X.crossF (ws.word (pa (p.1,!p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1,!p.2))) pay.fa)).flatMap ws.word ++ ws.word (pa (p.1,!p.2)))
    (V' := ws.word (pa (p.1,!p.2)) ++ (X.vacW pay.fb ++ X.vacW pay.fa))
    (by rw [List.flatMap_append,X.vacAddrs_words fits hb',X.vacAddrs_words fits ha',List.append_assoc])
    (by rw [List.append_assoc])
  have N := ndn_rotPastE T.strandPasses_mates fits.empty dual oldP oldX hJ' hT
  refine ⟨_,N.cast (by rw [List.flatMap_append,X.vacAddrs_words fits hb',X.vacAddrs_words fits ha']; rfl)
    (by simp),hb',ha',fun col vcol => ?_,
    triplesIn_rotPastE ((X.triplesIn_pairTransE fits hxc hb ha).mono fun _ h => Or.inr h) hTr⟩
  have vcol' : ∀ q ∈ p :: rest, Valid T.alphabet.dim (word q.1) (col q.1) := fun q hq =>
    vcol q (by simp only [List.mem_cons,List.mem_append] at hq ⊢; tauto)
  rw [hV col vcol']
  have carry := X.carries_pairTransE fits hxc hb ha
  have vport : ∀ q, q.1 ∈ es → Valid T.alphabet.dim (word q.1) (col q.1) →
      Valid T.alphabet.dim (ws.word (pa q)) (portColour col q) := by
    intro q hq vq
    rw [pf.word q.1 hq q.2]
    obtain ⟨e,b⟩ := q
    cases b
    · exact vq
    · exact valid_dualWord_reverse vq
  have vrows : ∀ rs : List (ℕ × Bool), (∀ q ∈ rs, q.1 ∈ es) → (∀ q ∈ rs, Valid T.alphabet.dim (word q.1) (col q.1)) →
      Valid T.alphabet.dim ((rs.map pa).flatMap ws.word) (rs.flatMap (portColour col)) := by
    intro rs
    induction rs with
    | nil => intros; exact List.Forall₂.nil
    | cons q rs ih =>
      intro h1 h2
      simp only [List.map_cons,List.flatMap_cons]
      exact List.rel_append (vport q (h1 q List.mem_cons_self) (h2 q List.mem_cons_self))
        (ih (fun r hr => h1 r (List.mem_cons_of_mem q hr)) (fun r hr => h2 r (List.mem_cons_of_mem q hr)))
  have vrest := vrows rest (fun q hq => hrow q (List.mem_cons_of_mem p hq))
    (fun q hq => vcol q (List.mem_append_left _ hq))
  have vp := vport p hp (vcol' p List.mem_cons_self)
  have lrest := fuseValid_length vrest
  have vo : Valid T.alphabet.dim ((rest.map pa).flatMap ws.word ++ ws.word (pa p))
      ((rest ++ [p]).flatMap (portColour col)) := by
    rw [List.flatMap_append,List.flatMap_singleton]; exact List.rel_append vrest vp
  have key := fedState_rot (dim := T.alphabet.dim) (R := (rest.map pa).flatMap ws.word) (P := ws.word (pa p)) (G := G) dual
    carry ((rest ++ [p]).flatMap (portColour col)) vo
  rw [List.flatMap_append,List.flatMap_singleton,List.take_left' lrest,List.drop_left' lrest] at key
  simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil]
  show pay.scale * _ = (pay.scale * _) * _
  rw [fedState_vlistS_pair,fedState_vlistS_pair]
  dsimp only [rotPay]
  rw [key]
  have hc := mul_ne_zero (X.tauScale_ne_zero (ws.word (pa (p.1,!p.2))) pay.fb)
    (X.tauScale_ne_zero (ws.word (pa (p.1,!p.2))) pay.fa)
  rw [mul_assoc pay.scale,← mul_assoc _ (_ * _),inv_mul_cancel₀ hc,one_mul]

/-- The colours of a row of ports, at an assignment valid on its ribbons, are an assignment of its word. -/
theorem valid_rowColours {cross : List ℕ} {word : ℕ → Word} {es : List ℕ} (pf : PortsFit ws cross pa word es)
    {col : ℕ → List ℕ} : ∀ rs : List (ℕ × Bool), (∀ q ∈ rs, q.1 ∈ es) →
      (∀ q ∈ rs, Valid T.alphabet.dim (word q.1) (col q.1)) →
      Valid T.alphabet.dim ((rs.map pa).flatMap ws.word) (rs.flatMap (portColour col))
  | [], _, _ => List.Forall₂.nil
  | q :: rs, h1, h2 => by
    simp only [List.map_cons,List.flatMap_cons]
    refine List.rel_append ?_ (valid_rowColours pf rs (fun r hr => h1 r (List.mem_cons_of_mem q hr))
      (fun r hr => h2 r (List.mem_cons_of_mem q hr)))
    rw [pf.word q.1 (h1 q List.mem_cons_self) q.2]
    obtain ⟨e,b⟩ := q
    cases b
    · exact h2 _ List.mem_cons_self
    · exact valid_dualWord_reverse (h2 _ List.mem_cons_self)

variable (F pa) in
/-- **A cap of two adjacent ports of a node** (Section 14): the genuine cap of the word at the second port, closing the
two ends of one ribbon between the ports `L` and `R`. -/
def capNFPay (q' : ℕ × Bool) (L R : List (ℕ × Bool)) (pay : NFPay K) : NFPay K :=
  { pay with map := capAtE F.e₀ (pa q') (L.map pa) (R.map pa) pay.map }

/-- The colours of a row read at an assignment updated on a ribbon the row avoids. -/
theorem flatMap_portColour_update {row : List (ℕ × Bool)} {e : ℕ} (avoid : ∀ r ∈ row, r.1 ≠ e)
    (col : ℕ → List ℕ) (l : List ℕ) :
    row.flatMap (portColour (Function.update col e l)) = row.flatMap (portColour col) := by
  refine List.flatMap_congr fun r hr => ?_
  simp only [portColour,Function.update_of_ne (avoid r hr)]

/-- **A cap of two adjacent ports keeps the represented function**, the ribbon of the two ports being summed. -/
theorem NFRep.cap {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}
    (pf : PortsFit ws cross pa word es) {L R : List (ℕ × Bool)} {q : ℕ × Bool}
    (hrow : ∀ r ∈ L ++ q :: (q.1,!q.2) :: R, r.1 ∈ es) (avoid : ∀ r ∈ L ++ R, r.1 ≠ q.1)
    {pay : NFPay K} {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S (L ++ q :: (q.1,!q.2) :: R) pay V) :
    T.NFRep X ws pa word S (L ++ R) (capNFPay F pa (q.1,!q.2) L R pay)
      (fun col => sumOver T.alphabet.dim (word q.1) (fun l => V (Function.update col q.1 l))) := by
  obtain ⟨G,hJ,hb,ha,hV,hTr⟩ := h
  have hq : q.1 ∈ es := hrow q (by simp)
  have wq : ws.word (pa q) = portWord word q := pf.word q.1 hq q.2
  have wq' : ws.word (pa (q.1,!q.2)) = portWord word (q.1,!q.2) := pf.word q.1 hq (!q.2)
  have dq : WordNode.dualWord (ws.word (pa (q.1,!q.2))) = ws.word (pa q) := by
    rw [wq',wq,portWord_flip,dualWord_dualWord]
  have old' := (fits.crossOld _ (pf.cross q.1 hq (!q.2))).1
  have hJ' := hJ.cast rfl (show ((L ++ q :: (q.1,!q.2) :: R).map pa).flatMap ws.word =
      (L.map pa).flatMap ws.word ++ ((WordNode.dualWord (ws.word (pa (q.1,!q.2))) ++ ws.word (pa (q.1,!q.2))) ++
        (R.map pa).flatMap ws.word) by rw [dq]; simp)
  have N := ndn_capAtE T.strandPasses_mates fits.empty old' hJ'
  refine ⟨_,N.cast rfl (by simp),hb,ha,fun col vcol => ?_,triplesIn_capAtE hTr⟩
  have vL := valid_rowColours pf L (fun r hr => hrow r (List.mem_append_left _ hr))
    (fun r hr => vcol r (List.mem_append_left _ hr))
  have lL := fuseValid_length vL
  have upd : ∀ l, Valid T.alphabet.dim (word q.1) l →
      V (Function.update col q.1 l) = pay.scale * fedState T.alphabet.dim (X.vacW pay.fb ++ X.vacW pay.fa) G
        (X.vlistS [pay.fb,pay.fa]) (L.flatMap (portColour col) ++
          ((portColour (Function.update col q.1 l) q ++ portColour (Function.update col q.1 l) (q.1,!q.2)) ++
            R.flatMap (portColour col))) := by
    intro l vl
    rw [hV _ fun r hr => ?_]
    · rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
        flatMap_portColour_update (fun r hr => avoid r (List.mem_append_left _ hr)),
        flatMap_portColour_update (fun r hr => avoid r (List.mem_append_right _ hr)),List.append_assoc]
    · by_cases e : r.1 = q.1
      · rw [e,Function.update_self]; exact vl
      · rw [Function.update_of_ne e]
        refine vcol r ?_
        simp only [List.mem_append,List.mem_cons] at hr ⊢
        rcases hr with hr | rfl | rfl | hr
        · exact Or.inl hr
        · exact absurd rfl e
        · exact absurd rfl e
        · exact Or.inr hr
  dsimp only [capNFPay]
  rw [sumOver_congr T.alphabet.dim (word q.1) upd,sumOver_mul_left,fedState_cap,List.flatMap_append,
    List.take_left' lL,List.drop_left' lL,dq,wq]
  congr 1
  obtain ⟨e,b⟩ := q
  cases b
  · refine sumOver_congr T.alphabet.dim _ fun l _ => ?_
    simp [portColour]
  · show sumOver T.alphabet.dim (word e) _ = sumOver T.alphabet.dim (WordNode.dualWord (word e)) _
    rw [sumOver_dualWord]
    refine sumOver_congr T.alphabet.dim _ fun l _ => ?_
    simp [portColour]

/-- The juxtaposed states of a concatenated list of factors, on an assignment of its word. -/
theorem vlistS_append : ∀ (l₁ l₂ : List (Option ℕ)) {x : List ℕ},
    Valid T.alphabet.dim (X.vlistW (l₁ ++ l₂)) x →
      X.vlistS (l₁ ++ l₂) x = X.vlistS l₁ (x.take (X.vlistW l₁).length) * X.vlistS l₂ (x.drop (X.vlistW l₁).length)
  | [], l₂, x, _ => by simp [vlistS,vlistW]
  | o :: l₁, l₂, x, vx => by
    have vx' : Valid T.alphabet.dim (X.vacW o ++ X.vlistW (l₁ ++ l₂)) x := by
      rw [← vlistW_cons]; exact vx
    have lo := fuseValid_length vx'.take_append
    simp only [List.cons_append,vlistS,vlistW_cons,List.length_append]
    rw [vlistS_append l₁ l₂ vx'.drop_append,List.take_take,min_eq_left (Nat.le_add_right _ _),List.drop_take,
      Nat.add_sub_cancel_left,List.drop_drop]
    ring

/-- The scale of prepending is a unit. -/
theorem vprependScale_ne_zero (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    X.vprependScale F ws o s fb fa ≠ 0 := by
  have hj : ∀ ω o', X.vjoinScale ω o' ≠ 0 := fun ω o' => by
    cases o' with
    | none => exact one_ne_zero
    | some _ => exact Units.ne_zero _
  cases o with
  | none => exact one_ne_zero
  | some ω =>
    cases s with
    | true => exact hj ω fb
    | false => exact mul_ne_zero (X.tauScale_ne_zero _ fb) (hj ω fa)

/-- The normalizing scale is nonzero. -/
theorem vnormScale_ne_zero : ∀ fs : List (Option ℕ × Bool), X.vnormScale F ws fs ≠ 0
  | [] => one_ne_zero
  | (o,s) :: fs => mul_ne_zero (X.vprependScale_ne_zero o s _ _) (vnormScale_ne_zero fs)

variable (F ws) in
/-- **The juxtaposition of two nodes** (Section 14): the two maps side by side, fed by the normalization of their four
factors. -/
def tensorPay (pay₁ pay₂ : NFPay K) : NFPay K where
  map := .comp (X.vnormE F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)])
    (.tensor pay₁.map pay₂.map)
  fb := (X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).1
  fa := (X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).2
  scale := pay₁.scale * pay₂.scale *
    (X.vnormScale F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)])⁻¹

/-- **Juxtaposing two nodes represents the product** of the represented functions (Section 14). -/
theorem NFRep.tensor {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) {row₁ row₂ : List (ℕ × Bool)} (hrow₁ : ∀ q ∈ row₁, q.1 ∈ es)
    {pay₁ pay₂ : NFPay K} {V₁ V₂ : (ℕ → List ℕ) → K} (h₁ : T.NFRep X ws pa word S row₁ pay₁ V₁)
    (h₂ : T.NFRep X ws pa word S row₂ pay₂ V₂) :
    T.NFRep X ws pa word S (row₁ ++ row₂) (X.tensorPay F ws pay₁ pay₂) (fun col => V₁ col * V₂ col) := by
  obtain ⟨G₁,hJ₁,hb₁,ha₁,hV₁,hT₁⟩ := h₁
  obtain ⟨G₂,hJ₂,hb₂,ha₂,hV₂,hT₂⟩ := h₂
  have hL : FactorsOK T [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hb₁
    · exact ha₁
    · exact hb₂
    · exact ha₂
  obtain ⟨hB,hA⟩ := X.factorOK_vnormF fits _ hL
  obtain ⟨GC,nC,fC⟩ := X.nfeeds_vnormE fits _ hL
  have e4 : X.vlistW ([(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)].map Prod.fst) =
      (X.vacW pay₁.fb ++ X.vacW pay₁.fa) ++ (X.vacW pay₂.fb ++ X.vacW pay₂.fa) := by
    simp [vlistW,List.append_assoc]
  have N := Expr.ndn_comp (nC.cast rfl e4) (Expr.ndn_tensor hJ₁ hJ₂)
  refine ⟨_,N.cast rfl (by simp),hB,hA,fun col vcol => ?_,triplesIn_comp.mpr
    ⟨(X.triplesIn_vnormE fits _ hL).mono fun _ h => Or.inr h,triplesIn_tensor.mpr ⟨hT₁,hT₂⟩⟩⟩
  have w2 : X.vlistW [pay₁.fb,pay₁.fa] = X.vacW pay₁.fb ++ X.vacW pay₁.fa := by simp [vlistW]
  have feed : FeedsVacua T.alphabet.dim
      (X.vacW (X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).1 ++
        X.vacW (X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).2)
      ((X.vacW pay₁.fb ++ X.vacW pay₁.fa) ++ (X.vacW pay₂.fb ++ X.vacW pay₂.fa)) GC
      (X.vlistS [(X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).1,
        (X.vnormF F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]).2])
      (fun x => X.vlistS [pay₁.fb,pay₁.fa] (x.take (X.vacW pay₁.fb ++ X.vacW pay₁.fa).length) *
        X.vlistS [pay₂.fb,pay₂.fa] (x.drop (X.vacW pay₁.fb ++ X.vacW pay₁.fa).length))
      (X.vnormScale F ws [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]) := by
    refine (fC.cast rfl e4).congr (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun x vx => ?_) rfl
    have vx' : Valid T.alphabet.dim (X.vlistW ([pay₁.fb,pay₁.fa] ++ [pay₂.fb,pay₂.fa])) x := by
      rw [show X.vlistW ([pay₁.fb,pay₁.fa] ++ [pay₂.fb,pay₂.fa]) =
        (X.vacW pay₁.fb ++ X.vacW pay₁.fa) ++ (X.vacW pay₂.fb ++ X.vacW pay₂.fa) by simp [vlistW]]
      exact vx
    have := X.vlistS_append [pay₁.fb,pay₁.fa] [pay₂.fb,pay₂.fa] vx'
    rw [w2] at this
    exact this
  have vr₁ := valid_rowColours pf row₁ hrow₁ (fun q hq => vcol q (List.mem_append_left _ hq))
  have l₁ := fuseValid_length vr₁
  dsimp only [tensorPay]
  rw [fedState_tensor feed,List.flatMap_append,List.take_left' l₁,List.drop_left' l₁,
    hV₁ col (fun q hq => vcol q (List.mem_append_left _ hq)),hV₂ col (fun q hq => vcol q (List.mem_append_right _ hq))]
  have hc := X.vnormScale_ne_zero (F := F) (ws := ws) [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)]
  rw [mul_assoc (pay₁.scale * pay₂.scale),inv_mul_cancel_left₀ hc]
  ring

/-- The word of a row read at the addresses of its ports is the concatenation of its port words. -/
theorem rowWord_fit {cross : List ℕ} {word : ℕ → Word} {es : List ℕ} (pf : PortsFit ws cross pa word es) :
    ∀ rs : List (ℕ × Bool), (∀ q ∈ rs, q.1 ∈ es) → (rs.map pa).flatMap ws.word = rs.flatMap (portWord word)
  | [], _ => rfl
  | q :: rs, h => by
    simp only [List.map_cons,List.flatMap_cons]
    rw [pf.word q.1 (h q List.mem_cons_self) q.2,rowWord_fit pf rs fun r hr => h r (List.mem_cons_of_mem q hr)]

/-- **A natural old coupon is a node of the fusion** (Section 14): its map is the coupon read as a
state, with no factor. -/
theorem NFRep.coupon {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}
    (pf : PortsFit ws cross pa word es) {l : ℕ} {ports : List (ℕ × Bool)} (hports : ∀ q ∈ ports, q.1 ∈ es) {a : ℕ}
    (ha : ws.word a = ports.flatMap (portWord word))
    (nat : ∀ s, IsNaturalState T.alphabet.dim T.q (T.pass s) (ports.flatMap (portWord word))
      (fun y => T.alphabet.coupon l [] (ports.flatMap (portWord word)) y [])) (hS : S (l,F.e₀,a)) :
    T.NFRep X ws pa word S ports ⟨.coupon l F.e₀ a,none,none,1⟩
      (fun col => vertexTensor T.alphabet ws word col (.inl l,ports)) := by
  have natProgram : ∀ p ∈ T.strandPasses, IsNaturalState T.alphabet.dim p.1 p.2 (ws.word a)
      (fun y => T.alphabet.coupon l [] (ws.word a) y []) := by
    intro p hp
    simp only [strandPasses,List.mem_cons,List.not_mem_nil,or_false] at hp
    rw [ha]
    rcases hp with rfl | rfl
    · exact nat false
    · exact nat true
  have N := Expr.ndn_couponState (A := T.alphabet) (ws := ws) (ps := T.strandPasses) l F.e₀ a fits.empty natProgram
  refine ⟨_,N.cast (by simp [vacW]) (by rw [ha,rowWord_fit pf ports hports]),T.factorOK_none true,
    T.factorOK_none false,fun col _ => ?_,triplesIn_coupon.mpr (Or.inl hS)⟩
  simp [vertexTensor,fedState,sumOver,vlistS,vacW,vacS,ha]

/-- **A vacuum node is a node of the fusion** (Section 14): its map is the identity of the word of its current,
fed by the vacuum as the factor of its shore. -/
theorem NFRep.vacuum {cross : List ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ} (pf : PortsFit ws cross pa word es) {s : Bool}
    {ω r : ℕ} (hω : ω ∈ T.vacua s) (hr : r ∈ es) (wr : word r = [(X.vacLetter ω,true)]) :
    T.NFRep X ws pa word S [(r,false)]
      ⟨.identity (pa (r,false)),if s then some ω else none,if s then none else some ω,1⟩
      (fun col => vertexTensor T.alphabet ws word col (.inl ω,[(r,false)])) := by
  have w1 : ws.word (pa (r,false)) = [(X.vacLetter ω,true)] := by
    rw [pf.word r hr false]; simp [portWord,wr]
  have hb : T.FactorOK true (if s then some ω else none) := by
    cases s
    · exact T.factorOK_none true
    · exact fun _ e => (Option.some.inj e) ▸ hω
  have ha : T.FactorOK false (if s then none else some ω) := by
    cases s
    · exact fun _ e => (Option.some.inj e) ▸ hω
    · exact T.factorOK_none false
  have wU : X.vacW (if s then some ω else none) ++ X.vacW (if s then none else some ω) = [(X.vacLetter ω,true)] := by
    cases s <;> simp [vacW]
  refine ⟨_,(Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) (pa (r,false))).cast
    (by rw [w1,wU]) (by simp),hb,ha,fun col vcol => ?_,triplesIn_identity _⟩
  have vr : Valid T.alphabet.dim [(X.vacLetter ω,true)] (col r) := by
    have := vcol (r,false) List.mem_cons_self
    rwa [wr] at this
  obtain ⟨b,hcol⟩ : ∃ b, col r = [b] := by
    generalize col r = c at vr ⊢
    cases vr with | cons _ t => cases t; exact ⟨_,rfl⟩
  have ec : [(r,false)].flatMap (portColour col) = [b] := by simp [portColour,hcol]
  show vertexTensor T.alphabet ws word col (.inl ω,[(r,false)]) = 1 * fedState T.alphabet.dim
      (X.vacW (if s then some ω else none) ++ X.vacW (if s then none else some ω)) (fun o i => if o = i then 1 else 0)
      (X.vlistS [if s then some ω else none,if s then none else some ω]) ([(r,false)].flatMap (portColour col))
  rw [ec,wU,one_mul]
  unfold fedState
  rw [MagicBlocks.sumOver_delta T.alphabet.dim [(X.vacLetter ω,true)] [b] (hcol ▸ vr)]
  cases s <;> simp [vertexTensor,portWord,portColour,wr,hcol,vlistS,vacW,vacS]

/-- The factor of an open factor of an owner and the map left in its place: a vacuum coupon becomes the identity of its
word, fed by the vacuum; the empty type and a cup stay. -/
def factorSplit : Expr → Option ℕ × Expr
  | .coupon l _ y => (some l,.identity y)
  | .identity w => (none,.identity w)
  | .cup w => (none,.cup w)
  | .cap w => (none,.cap w)
  | .comp f g => (none,.comp f g)
  | .tensor f g => (none,.tensor f g)

/-- **An open factor of an owner, split** (Section 14): the map left in its place feeds the vacuum of the factor
to the open factor. -/
theorem factorSplit_nfeeds {s : Bool} {e : Expr}
    (he : T.OpenFactor ws s e)
    (typed : ∀ l x y, e = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)])
    (cupOld : ∀ w, e = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) :
    T.FactorOK s (factorSplit e).1 ∧
      (factorSplit e).2.NFeeds T.alphabet ws T.strandPasses (X.vacW (factorSplit e).1) (e.tgt ws)
        (X.vacS (factorSplit e).1) (fun m => e.eval T.alphabet ws m []) 1 := by
  rcases he with (⟨w,rfl,hw⟩ | ⟨l,hl,x,y,rfl⟩) | ⟨w,rfl⟩
  · refine ⟨T.factorOK_none s,_,(Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) w).cast hw rfl,
      fun m vm => ?_⟩
    have vm' : Valid T.alphabet.dim [] m := by rw [← hw]; exact vm
    cases vm'
    simp [factorSplit,vacW,vacS,sumOver,Expr.eval]
  · obtain ⟨hx,hy⟩ := typed l x y rfl
    refine ⟨fun _ e => (Option.some.inj e) ▸ hl,_,
      (Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) y).cast (by rw [hy]; rfl) rfl,
      fun m vm => ?_⟩
    have vm' : Valid T.alphabet.dim [(X.vacLetter l,true)] m := by rw [← hy]; exact vm
    show sumOver T.alphabet.dim [(X.vacLetter l,true)]
        (fun u' => (if m = u' then (1 : K) else 0) * T.alphabet.coupon l [] [(X.vacLetter l,true)] u' []) =
      1 * (Expr.coupon l x y).eval T.alphabet ws m []
    rw [MagicBlocks.sumOver_delta T.alphabet.dim _ m vm',one_mul]
    simp [Expr.eval,hx,hy]
  · refine ⟨T.factorOK_none s,_,ndn_cup T.strandPasses_mates w (cupOld w rfl),fun m _ => ?_⟩
    simp [factorSplit,vacW,vacS,sumOver,Expr.eval]

/-- The map left by splitting an open factor writes no coupon. -/
theorem triplesIn_factorSplit {P : ℕ × ℕ × ℕ → Prop} {ws' : WordProgram} {s : Bool} {e : Expr}
    (h : T.OpenFactor ws' s e) : TriplesIn P (factorSplit e).2 := by
  rcases h with (⟨w,rfl,_⟩ | ⟨l,_,x,y,rfl⟩) | ⟨w,rfl⟩
  · exact triplesIn_identity _
  · exact triplesIn_identity _
  · exact triplesIn_cup _

/-- **An owner in the owner form is a node of the fusion** (Section 14): its map with the vacuum factors replaced by the
identities of their words, fed by the two vacua. -/
theorem NFRep.owner {cross : List ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}
    (pf : PortsFit ws cross pa word es) {ports : List (ℕ × Bool)} (hports : ∀ q ∈ ports, q.1 ∈ es)
    {vb va J₀ : Expr} (hb : T.OpenFactor ws true vb) (ha : T.OpenFactor ws false va)
    (tb : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)])
    (ta : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)])
    (cb : ∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w))
    (ca : ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w))
    (hsrc : J₀.src ws = vb.tgt ws ++ va.tgt ws) (htgt : J₀.tgt ws = ports.flatMap (portWord word))
    (tJ : J₀.Typed ws) (hS : ∀ c ∈ recipeTriples J₀, S c)
    (nat : ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J₀.src ws) (J₀.tgt ws) (J₀.eval T.alphabet ws)) :
    T.NFRep X ws pa word S ports
      ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀,(factorSplit vb).1,(factorSplit va).1,1⟩
      (fun col => vertexTensor T.alphabet ws word col (.inr (.comp (.tensor vb va) J₀),ports)) := by
  obtain ⟨okb,Gb,nb,fb⟩ := X.factorSplit_nfeeds hb tb cb
  obtain ⟨oka,Ga,na,fa⟩ := X.factorSplit_nfeeds ha ta ca
  have hV : J₀.tgt ws = (ports.map pa).flatMap ws.word := by rw [htgt,rowWord_fit pf ports hports]
  have nJ : J₀.NDen T.alphabet ws T.strandPasses (vb.tgt ws ++ va.tgt ws) ((ports.map pa).flatMap ws.word)
      (J₀.eval T.alphabet ws) := by
    refine ⟨⟨hsrc,hV,fun _ _ _ _ => rfl,tJ⟩,fun p hp => ?_⟩
    simp only [strandPasses,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · have := nat false; rwa [hsrc,hV] at this
    · have := nat true; rwa [hsrc,hV] at this
  have N := Expr.ndn_comp (Expr.ndn_tensor nb na) nJ
  refine ⟨_,N,okb,oka,fun col _ => ?_,triplesIn_comp.mpr ⟨triplesIn_tensor.mpr
    ⟨triplesIn_factorSplit hb,triplesIn_factorSplit ha⟩,fun c hc => Or.inl (hS c hc)⟩⟩
  dsimp only
  rw [one_mul,fedState_vlistS_pair,fedState_comp_feeds (fb.tensor fa),mul_one,one_mul]
  show (Expr.comp (.tensor vb va) J₀).eval T.alphabet ws (ports.flatMap (portColour col)) [] = _
  rw [Expr.eval_comp_def,ite_eq_left (show (Expr.tensor vb va).tgt ws = J₀.src ws from hsrc.symm)]
  unfold fedState
  refine sumOver_congr T.alphabet.dim _ fun m _ => ?_
  rw [Expr.eval_tensor_def]
  simp

variable (F) in
/-- **The owner of a final node** (Section 14): the map of the node fed by the vacuum coupons of its two factors. -/
def ownerRecipe (pay : NFPay K) : Expr := .comp (.tensor (X.vexprE F pay.fb) (X.vexprE F pay.fa)) pay.map

/-- **The owner of a final node reads the state of the node.** -/
theorem eval_ownerRecipe {cross : List ℕ} (fits : T.FuseFits X F ws cross) {pay : NFPay K} {W : Word}
    {G : List ℕ → List ℕ → K} (hb : T.FactorOK true pay.fb) (ha : T.FactorOK false pay.fa)
    (hJ : pay.map.NDen T.alphabet ws T.strandPasses (X.vacW pay.fb ++ X.vacW pay.fa) W G) (y : List ℕ)
    (vy : Valid T.alphabet.dim W y) :
    (X.ownerRecipe F pay).eval T.alphabet ws y [] =
      fedState T.alphabet.dim (X.vacW pay.fb ++ X.vacW pay.fa) G (X.vlistS [pay.fb,pay.fa]) y := by
  have D := Expr.den_comp (Expr.den_tensor (X.den_vexprE fits hb) (X.den_vexprE fits ha)) hJ.1
  refine (D.2.2.1 y [] vy List.Forall₂.nil).trans ?_
  unfold fedState
  refine sumOver_congr T.alphabet.dim _ fun x vx => ?_
  rw [X.vlistS_pair vx]

/-- **The owner of a final node is in the owner normal form** (for Lemma 14.13): two vacuum factors
of the two banks, each a
vacuum coupon or the identity of the empty word, and a map natural for both strands. -/
theorem ownerNormalForm_ownerRecipe {cross : List ℕ} (fits : T.FuseFits X F ws cross) {pay : NFPay K} {W : Word}
    {G : List ℕ → List ℕ → K} (hb : T.FactorOK true pay.fb) (ha : T.FactorOK false pay.fa)
    (hJ : pay.map.NDen T.alphabet ws T.strandPasses (X.vacW pay.fb ++ X.vacW pay.fa) W G) :
    T.OwnerNormalForm ws (X.ownerRecipe F pay) := by
  have fac : ∀ s (o : Option ℕ), T.FactorOK s o → T.VacuumFactor ws s (X.vexprE F o) := by
    intro s o h
    cases o with
    | none => exact Or.inl ⟨F.e₀,rfl,fits.empty⟩
    | some ω => exact Or.inr ⟨ω,h ω rfl,F.e₀,_,rfl⟩
  refine ⟨_,_,pay.map,rfl,fac true _ hb,fac false _ ha,fun s => ?_⟩
  refine hJ.1.natural (hJ.2 (T.q,T.pass s) ?_)
  cases s <;> simp [strandPasses]

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
