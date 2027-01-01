module

public import SymPlGH.Even.Direct.White.WhitePetalFuseBend
public import SymPlGH.Even.Direct.Table.TableFolds
public import SymPlGH.Even.Direct.Route.RouteMemCoupon
public import SymPlGH.Even.Direct.IslandRecipe
public import SymPlGH.Even.Direct.CompletedOwner
public import SymPlGH.Even.Direct.White.WhitePetalRegionNatural

/-!
# The transport of a current and the splitting of a current, as recipes

Section 14. The table of the
folded extraction gives the transport `β_(X,M) : X M → M' X` of a current through an old word, read on its map type,
and the adjoint `R^*` of the product of two currents, a state typed by its input followed by its outputs. With their
current legs bent they are maps of the recipe language:

* `ReplayTable.tauE`: the transport of the current `M` through `X`, its input current bent to the end of its output and
  its output current bent to the front of its input, a map `(M', true) X → X (M, true)`, `M' = transported X M`; fed by
  the vacuum of `M'` it is `c · x ⊗ ω_M` (`ReplayTable.tauE_vacuum`), by the vacuum law at the output of the transport
  (`FoldedExtraction.transportCoVacuum`: Section 14 read through the adjoint rule `β⁻¹ = β†`);
* `ReplayTable.currentSplitE`: the adjoint product bent into a map `(C, true) → (L, true) (R, true)` carrying `ω_C` to
  `c · ω_L ⊗ ω_R` (`ReplayTable.currentSplitE_vacuum`).

Both are natural for the passages of both strands (`ReplayTable.ndn_tauE`, `ReplayTable.ndn_currentSplitE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The transport coupon in the replay alphabet is its old coupon. -/
theorem alphabet_coupon_transportLabel : T.alphabet.coupon T.transportLabel = T.old.coupon T.transportLabel := by
  obtain ⟨-,h3,h4,h5,hs⟩ := T.transportApart
  have h1 : T.transportLabel ≠ T.strip false := (hs false).1
  have h2 : T.transportLabel ≠ T.strip true := (hs true).1
  funext U V o i
  simp [alphabet,physicalAlphabet,h1,h2,h3,h4,h5]

/-- The dual of a word of old letters has old letters. -/
theorem old_dualWord {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) : ∀ a ∈ WordNode.dualWord W, a.1 ∈ T.oldLetters := by
  intro a ha
  simp only [WordNode.dualWord,List.mem_map,List.mem_reverse] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact old b hb

omit [StarRing K] in
/-- The sum over the assignments of a one-letter word. -/
theorem sumOver_single (dim : ℕ → ℕ) (x : Letter) (f : List ℕ → K) :
    sumOver dim [x] f = ∑ a : Fin (dim x.1), f [a.val] := by
  simp [sumOver]

/-- **The transport of a current across a word, its current legs bent** (Section 14): the transport coupon from
`a` (typed `X (M, false)`) to `b` (typed `(M', false) X`), its input current bent to the end of its output (the cup at
`c`, the identity of `(M, true)` at `m`) and its output current bent to the front of its input (the cap at `c'`, the
identity of `(M', true)` at `m'`): a map `(M', true) X → X (M, true)` (`X` at `x`). -/
def tauE (e₀ x a b c m c' m' : ℕ) : Expr :=
  bendOutE e₀ c' m' [x,m] (bendInE e₀ c m [x] (.coupon T.transportLabel a b))

variable {T}

/-- **The value of the bent transport**: the transport read at the first input index followed by the word of the output,
and the word of the input followed by the last output index. -/
theorem den_tauE {ws : WordProgram} {e₀ x a b c m c' m' : ℕ} {Xw : Word} {M M' : ℕ} (empty : ws.word e₀ = [])
    (hx : ws.word x = Xw) (ha : ws.word a = Xw ++ [(M,false)]) (hb : ws.word b = (M',false) :: Xw)
    (hc : ws.word c = [(M,false)]) (hm : ws.word m = [(M,true)]) (hc' : ws.word c' = [(M',false)])
    (hm' : ws.word m' = [(M',true)]) :
    (T.tauE e₀ x a b c m c' m').Den T.alphabet ws ([(M',true)] ++ Xw) (Xw ++ [(M,true)])
      (fun o i => T.old.coupon T.transportLabel (Xw ++ [(M,false)]) ((M',false) :: Xw)
        (i.take 1 ++ o.take Xw.length) (i.drop 1 ++ o.drop Xw.length)) := by
  have hβ := (Expr.den_coupon (A := T.alphabet) (ws := ws) T.transportLabel a b).cast
    (show ws.word a = [x].flatMap ws.word ++ [(M,false)] by simp [ha,hx]) rfl
  have D1 := (den_bendInE (y := (M,false)) empty hc (by simpa using hm) hβ).cast rfl
    (show ws.word b ++ [((M,false).1,!(M,false).2)] = [(M',false)] ++ [x,m].flatMap ws.word by simp [hb,hx,hm])
  have D2 := den_bendOutE (y := (M',false)) empty hc' (by simpa using hm') D1
  refine (D2.cast (by simp [hx]) (by simp [hx,hm])).congr fun o i _ vi => ?_
  obtain ⟨k,i',rfl⟩ : ∃ k i', i = k :: i' := by
    cases vi with
    | cons _ _ => exact ⟨_,_,rfl⟩
  rw [ha,hb,alphabet_coupon_transportLabel]
  simp

/-- **The bent transport on the vacuum** (Section 14 through the adjoint rule): fed at its input `(M', true)` by the
vacuum of `M' = transported X M`, it is `c · x ⊗ ω_M`. -/
theorem tauE_vacuum {X : T.FoldedExtraction} {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {Xw : Word} (oldX : ∀ a ∈ Xw, a.1 ∈ T.oldLetters) (basedX : PathChain T.letterPath 1 Xw)
    (z x : List ℕ) (vz : Valid T.alphabet.dim Xw z) (vx : Valid T.alphabet.dim Xw x) (u : List ℕ)
    (vu : Valid T.alphabet.dim [(X.vacLetter ω,true)] u) :
    sumOver T.alphabet.dim [(X.transported Xw (X.vacLetter ω),true)] (fun u' =>
        T.old.coupon T.transportLabel (Xw ++ [(X.vacLetter ω,false)]) ((X.transported Xw (X.vacLetter ω),false) :: Xw)
          ((u' ++ x).take 1 ++ (z ++ u).take Xw.length) ((u' ++ x).drop 1 ++ (z ++ u).drop Xw.length) *
        T.alphabet.coupon (X.vacuumOf (X.transported Xw (X.vacLetter ω))) []
          [(X.transported Xw (X.vacLetter ω),true)] u' []) =
      (((X.transportScale Xw (X.vacLetter ω))⁻¹ : Kˣ) : K) * (if z = x then 1 else 0) *
        T.alphabet.coupon ω [] [(X.vacLetter ω,true)] u [] := by
  set M := X.vacLetter ω with hM
  set M' := X.transported Xw M with hM'
  obtain ⟨hω',lω'⟩ := X.transportMem s ω hω Xw oldX basedX
  rw [← hM,← hM'] at hω' lω'
  have oldM' : M' ∈ T.oldLetters := X.transportedOld Xw M (X.letterOld s ω hω)
  obtain ⟨a,ha,rfl⟩ : ∃ a, a < T.alphabet.dim M ∧ u = [a] := by
    cases vu with
    | cons h t => cases t; exact ⟨_,h,rfl⟩
  have lz := fuseValid_length vz
  have law := X.transportCoVacuum s ω hω Xw oldX basedX x z (T.valid_old_dim oldX vx) (T.valid_old_dim oldX vz) a
    (by rwa [← T.dim_old (X.letterOld s ω hω)])
  rw [← hM,← hM'] at law
  rw [T.sumOver_old_dim _ (by simpa using oldM'),sumOver_single,T.alphabet_coupon_vacuum hω,
    T.alphabet_coupon_vacuum hω']
  rw [← law]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [List.take_left' lz,List.drop_left' lz]
  simp

variable (T) in
/-- The passages of the two strands, each with its `q` colours. -/
def strandPasses : List (ℕ × Blocks K) := [(T.q,T.pass false),(T.q,T.pass true)]

/-- The passages of the two strands are magic arrays on the old letters whose dual letters carry the mates. -/
theorem strandPasses_mates : ∀ p ∈ T.strandPasses, PassageMates T.alphabet.dim T.oldLetters p := by
  intro p hp
  simp only [strandPasses,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨T.magic_alphabet false,fun x hx => T.mate false x hx⟩
  · exact ⟨T.magic_alphabet true,fun x hx => T.mate true x hx⟩

/-- A state of old letters natural for the old dimensions and both strands is natural for the listed passages. -/
theorem strandPasses_natural {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {t : List ℕ → K}
    (nat : ∀ s, IsNaturalState T.old.dim T.q (T.pass s) W t) :
    ∀ p ∈ T.strandPasses, IsNaturalState T.alphabet.dim p.1 p.2 W t := by
  intro p hp
  simp only [strandPasses,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact T.isNaturalState_alphabet old (nat false)
  · exact T.isNaturalState_alphabet old (nat true)

/-- **The bent transport is natural** for both strands (Section 14). -/
theorem ndn_tauE {X : T.FoldedExtraction} {ws : WordProgram} {e₀ x a b c m c' m' : ℕ}
    {Xw : Word} {M : ℕ} (oldX : ∀ a ∈ Xw, a.1 ∈ T.oldLetters) (oldM : M ∈ T.oldLetters)
    (basedX : PathChain T.letterPath 1 Xw) (empty : ws.word e₀ = []) (hx : ws.word x = Xw)
    (ha : ws.word a = Xw ++ [(M,false)]) (hb : ws.word b = (X.transported Xw M,false) :: Xw)
    (hc : ws.word c = [(M,false)]) (hm : ws.word m = [(M,true)]) (hc' : ws.word c' = [(X.transported Xw M,false)])
    (hm' : ws.word m' = [(X.transported Xw M,true)]) :
    (T.tauE e₀ x a b c m c' m').NDen T.alphabet ws T.strandPasses ([(X.transported Xw M,true)] ++ Xw)
      (Xw ++ [(M,true)])
      (fun o i => T.old.coupon T.transportLabel (Xw ++ [(M,false)]) ((X.transported Xw M,false) :: Xw)
        (i.take 1 ++ o.take Xw.length) (i.drop 1 ++ o.drop Xw.length)) := by
  have oldM' : X.transported Xw M ∈ T.oldLetters := X.transportedOld Xw M oldM
  have oldA : ∀ a' ∈ ws.word a, a'.1 ∈ T.oldLetters := by
    rw [ha]; intro a' h'
    rcases List.mem_append.mp h' with h | h
    · exact oldX a' h
    · rw [List.mem_singleton.mp h]; exact oldM
  have oldB : ∀ a' ∈ ws.word b, a'.1 ∈ T.oldLetters := by
    rw [hb]; intro a' h'
    rcases List.mem_cons.mp h' with h | h
    · rw [h]; exact oldM'
    · exact oldX a' h
  have natβ : ∀ p ∈ T.strandPasses, IsNaturalMap T.alphabet.dim p.1 p.2 (ws.word a) (ws.word b)
      (T.alphabet.coupon T.transportLabel (ws.word a) (ws.word b)) := by
    intro p hp
    simp only [strandPasses,List.mem_cons,List.not_mem_nil,or_false] at hp
    have nat : ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (ws.word a) (ws.word b)
        (T.alphabet.coupon T.transportLabel (ws.word a) (ws.word b)) := by
      intro s
      rw [alphabet_coupon_transportLabel]
      refine T.isNaturalMap_alphabet oldA oldB ?_
      rw [ha,hb]
      exact X.transportMapNatural Xw M oldX oldM basedX s
    rcases hp with rfl | rfl
    · exact nat false
    · exact nat true
  have Nβ : (Expr.coupon T.transportLabel a b).NDen T.alphabet ws T.strandPasses ([x].flatMap ws.word ++ [(M,false)])
      (ws.word b) (T.alphabet.coupon T.transportLabel (ws.word a) (ws.word b)) :=
    ⟨(Expr.den_coupon (A := T.alphabet) (ws := ws) T.transportLabel a b).cast (by simp [ha,hx]) rfl,
      fun p hp => fuseNatural_cast (natβ p hp) (by simp [ha,hx]) rfl⟩
  have N1 := (ndn_bendInE (y := (M,false)) T.strandPasses_mates empty hc (by simpa using hm) oldM Nβ).cast rfl
    (show ws.word b ++ [((M,false).1,!(M,false).2)] = [(X.transported Xw M,false)] ++ [x,m].flatMap ws.word by
      simp [hb,hx,hm])
  have N2 := ndn_bendOutE (y := (X.transported Xw M,false)) T.strandPasses_mates empty hc' (by simpa using hm') oldM' N1
  exact (den_tauE empty hx ha hb hc hm hc' hm').ndn ((N2.cast (by simp [hx]) (by simp [hx,hm])))

/-- **The splitting of a current** (Section 14): the adjoint product coupon of the label `lab` at `pw` (typed
`(C, false) (L, true) (R, true)`) with its first letter (at `s₁`) bent into the input `(C, true)` (at `c`), the output
`(L, true) (R, true)` at `l` and `r`. -/
def currentSplitE (e₀ c s₁ pw l r lab : ℕ) : Expr := bendE e₀ s₁ [c] [l,r] (.coupon lab e₀ pw)

/-- **The value of the splitting of a current**: the adjoint product read at the reversed input followed by the
output. -/
theorem den_currentSplitE {ws : WordProgram} {e₀ c s₁ pw l r lab C L R : ℕ} (empty : ws.word e₀ = [])
    (hc : ws.word c = [(C,true)]) (hs : ws.word s₁ = [(C,false)]) (hpw : ws.word pw = [(C,false),(L,true),(R,true)])
    (hl : ws.word l = [(L,true)]) (hr : ws.word r = [(R,true)]) :
    (currentSplitE e₀ c s₁ pw l r lab).Den T.alphabet ws [(C,true)] [(L,true),(R,true)]
      (fun o i => T.alphabet.coupon lab [] [(C,false),(L,true),(R,true)] (i.reverse ++ o) []) := by
  have pw' : ws.word pw = ws.word s₁ ++ [l,r].flatMap ws.word := by rw [hpw,hs]; simp [hl,hr]
  have hβ := (Expr.den_coupon (A := T.alphabet) (ws := ws) lab e₀ pw).cast empty pw'
  have hI : [c].flatMap ws.word = WordNode.dualWord (ws.word s₁) := by rw [hs]; simp [hc,WordNode.dualWord]
  refine ((den_bendE empty hI hβ).cast (by simp [hc]) (by simp [hl,hr])).congr fun o i _ _ => ?_
  rw [empty,hpw]

/-- **The splitting of a current on the vacuum** (Section 14): `R^* ω_C = c · ω_L ⊗ ω_R`, `C` the product current. -/
theorem currentSplitE_vacuum {X : T.FoldedExtraction} {s : Bool} {ωL ωR : ℕ} (hL : ωL ∈ T.vacua s)
    (hR : ωR ∈ T.vacua s) (o : List ℕ)
    (vo : Valid T.alphabet.dim [(X.vacLetter ωL,true),(X.vacLetter ωR,true)] o) :
    sumOver T.alphabet.dim [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),true)] (fun u =>
        T.alphabet.coupon (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) []
          [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),(X.vacLetter ωL,true),(X.vacLetter ωR,true)]
          (u.reverse ++ o) [] *
        T.alphabet.coupon (X.vacuumOf (X.productLetter (X.vacLetter ωR) (X.vacLetter ωL))) []
          [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),true)] u []) =
      (X.productAdjointScale (X.vacLetter ωR) (X.vacLetter ωL) : K) *
        (T.alphabet.coupon ωL [] [(X.vacLetter ωL,true)] (o.take 1) [] *
          T.alphabet.coupon ωR [] [(X.vacLetter ωR,true)] (o.drop 1) []) := by
  obtain ⟨b,a,rfl,hb,ha⟩ : ∃ b a, o = [b,a] ∧ b < T.alphabet.dim (X.vacLetter ωL) ∧
      a < T.alphabet.dim (X.vacLetter ωR) := by
    cases vo with
    | cons h1 t => cases t with
      | cons h2 t2 => cases t2; exact ⟨_,_,rfl,h1,h2⟩
  obtain ⟨hC,lC⟩ := X.productMem s ωR hR ωL hL
  have oldL := X.letterOld s ωL hL
  have oldR := X.letterOld s ωR hR
  have oldC := X.productLetterOld _ _ oldR oldL
  have law := X.productAdjointVacuum s ωR hR ωL hL a b (by rwa [← T.dim_old oldR]) (by rwa [← T.dim_old oldL])
  have e1 : [b,a].take 1 = [b] := rfl
  have e2 : [b,a].drop 1 = [a] := rfl
  have e3 : ∀ a' : ℕ, [a'].reverse ++ [b,a] = [a',b,a] := fun _ => rfl
  rw [T.sumOver_old_dim _ (by simpa using oldC),sumOver_single,T.alphabet_coupon_old (X.productAdjointOld _ _).1,
    T.alphabet_coupon_vacuum hL,T.alphabet_coupon_vacuum hR,T.alphabet_coupon_vacuum hC,e1,e2]
  simp only [e3]
  rw [law]
  ring

/-- **The splitting of a current is natural** for both strands (Section 14). -/
theorem ndn_currentSplitE {X : T.FoldedExtraction} {s : Bool} {ωL ωR : ℕ} (hL : ωL ∈ T.vacua s)
    (hR : ωR ∈ T.vacua s) {ws : WordProgram} {e₀ c s₁ pw l r : ℕ} (empty : ws.word e₀ = [])
    (hc : ws.word c = [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),true)])
    (hs : ws.word s₁ = [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false)])
    (hpw : ws.word pw = [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),(X.vacLetter ωL,true),
      (X.vacLetter ωR,true)])
    (hl : ws.word l = [(X.vacLetter ωL,true)]) (hr : ws.word r = [(X.vacLetter ωR,true)]) :
    (currentSplitE e₀ c s₁ pw l r (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL))).NDen T.alphabet ws
      T.strandPasses [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),true)]
      [(X.vacLetter ωL,true),(X.vacLetter ωR,true)]
      (fun o i => T.alphabet.coupon (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) []
        [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),(X.vacLetter ωL,true),(X.vacLetter ωR,true)]
        (i.reverse ++ o) []) := by
  have oldL := X.letterOld s ωL hL
  have oldR := X.letterOld s ωR hR
  have oldC := X.productLetterOld _ _ oldR oldL
  have pw' : ws.word pw = ws.word s₁ ++ [l,r].flatMap ws.word := by rw [hpw,hs]; simp [hl,hr]
  have hI : [c].flatMap ws.word = WordNode.dualWord (ws.word s₁) := by rw [hs]; simp [hc,WordNode.dualWord]
  have oldPw : ∀ a ∈ ws.word pw, a.1 ∈ T.oldLetters := by
    rw [hpw]; intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact oldC
    · exact oldL
    · exact oldR
  have oldS : MagicBlocks.OnWord T.oldLetters (ws.word s₁) := by
    rw [hs]; intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rw [ha]; exact oldC
  obtain ⟨hOld,hLoc,hVac⟩ := X.productAdjointOld (X.vacLetter ωR) (X.vacLetter ωL)
  have natβ : ∀ p ∈ T.strandPasses, IsNaturalState T.alphabet.dim p.1 p.2 (ws.word pw)
      (fun y => T.alphabet.coupon (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) [] (ws.word pw) y []) := by
    rw [T.alphabet_coupon_old hOld]
    exact T.strandPasses_natural oldPw (T.couponNatural _ hOld hLoc hVac (ws.word pw) oldPw)
  have hβ := (Expr.ndn_couponState (A := T.alphabet) (ws := ws) (ps := T.strandPasses) _ e₀ pw empty natβ).cast rfl pw'
  have N : (currentSplitE e₀ c s₁ pw l r (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL))).NDen T.alphabet ws
      T.strandPasses [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),true)]
      [(X.vacLetter ωL,true),(X.vacLetter ωR,true)] _ :=
    (ndn_bendE T.strandPasses_mates empty hI oldS hβ).cast (by simp [hc]) (by simp [hl,hr])
  exact (den_currentSplitE empty hc hs hpw hl hr).ndn N

end ReplayTable

end SymPlGH.Record.Direct
