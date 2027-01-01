module

public import SymPlGH.Even.Direct.White.WhiteBigonHostDuality
public import SymPlGH.Even.Direct.Leaf.LeafMatrix
public import SymPlGH.Even.Direct.Leaf.LeafLaw
/-!
# A strip on a corner stem is a host passage on the corner, on the drawing

See Section 14. The coupon of a host passage node reads
`Γ^Y_{t s}(E_{a' b'})_{a b}` at the host ribbons `a` (into the passage), `a'`, `b'` (the ends of the segment), `b`
(out of the passage) and the assignments `s` of its `Y` input and `t` of its `Y` output (`vertexTensor_hostPass`).
A strip of the shore `s` on the stem of a corner, summed over the leg between them, is the host passage of its
word on the segment of that corner alone (`strip_hostPass_region`): the crossing of a gate stem moved onto the host
edge of the adjacent corner leaf (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

omit [StarRing K] in
/-- The host pass entry, in terms of the host passage. -/
theorem hostPassEntryOf_eq {q : ℕ}
    (hb : Word → List ℕ → List ℕ → Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K)
    (x : Letter) (Y D : Word) (hD : D.length = Y.length) (t s : List ℕ) (ht : t.length = Y.length)
    (hs : s.length = Y.length) (a a' b' b : ℕ) (ha : a < q) (ha' : a' < q) (hb' : b' < q) (hbq : b < q) :
    hostPassEntryOf q hb ([x] ++ [x] ++ D ++ [x] ++ [x] ++ Y) ([a] ++ [b] ++ s.reverse ++ [b'] ++ [a'] ++ t) =
      hb Y t s (Matrix.single ⟨a',ha'⟩ ⟨b',hb'⟩ 1) ⟨a,ha⟩ ⟨b,hbq⟩ := by
  have hm : ((x :: x :: (D ++ x :: x :: Y)).length - 4) / 2 = Y.length := by
    have hl : (x :: x :: (D ++ x :: x :: Y)).length = 2 * Y.length + 4 := by
      simp only [List.length_cons,List.length_append,hD]; omega
    rw [hl]; omega
  have hY : (x :: x :: (D ++ x :: x :: Y)).drop (Y.length + 4) = Y := by
    rw [show x :: x :: (D ++ x :: x :: Y) = (x :: x :: (D ++ [x,x])) ++ Y by simp,
      show Y.length + 4 = (x :: x :: (D ++ [x,x])).length by simp [hD],List.drop_left]
  have hs' : s.reverse.length = Y.length := by simp [hs]
  have e₁ : (s.reverse ++ b' :: a' :: t).drop Y.length = b' :: a' :: t := by
    rw [← hs']; simp
  have e₂ : (s.reverse ++ b' :: a' :: t).drop (Y.length + 1) = a' :: t := by
    rw [show s.reverse ++ b' :: a' :: t = (s.reverse ++ [b']) ++ a' :: t by simp]
    exact List.drop_left' (by simp [hs])
  have e₃ : (s.reverse ++ b' :: a' :: t).drop (Y.length + 2) = t := by
    rw [show s.reverse ++ b' :: a' :: t = (s.reverse ++ [b',a']) ++ t by simp]
    exact List.drop_left' (by simp [hs])
  have e₄ : (s.reverse ++ b' :: a' :: t).take Y.length = s.reverse := by
    rw [← hs']; simp
  simp only [hostPassEntryOf,List.singleton_append,List.cons_append,List.nil_append,List.append_assoc,hm,hY,
    e₁,e₂,e₃,e₄,List.reverse_reverse,List.headD_cons]
  simp [ha,ha',hb',hbq]

/-- **The tensor of a host passage node** (Section 14). -/
theorem vertexTensor_hostPass (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (g : HostPassage) (Y : Word)
    (wIn : word g.hostIn = [(T.L.host,false)]) (wSegIn : word g.segIn = [(T.L.host,false)])
    (wSegOut : word g.segOut = [(T.L.host,false)]) (wOut : word g.hostOut = [(T.L.host,false)])
    (wY : word g.yIn = Y) (wY' : word g.yOut = Y)
    (a a' b' b : Fin T.q) (ca : c g.hostIn = [a.val]) (ca' : c g.segIn = [a'.val]) (cb' : c g.segOut = [b'.val])
    (cb : c g.hostOut = [b.val]) (ls : (c g.yIn).length = Y.length) (lt : (c g.yOut).length = Y.length) :
    vertexTensor T.alphabet ws word c (hostPassNode T.hostPass g) =
      T.hostPassValue Y (c g.yIn) (c g.yOut) a' b' a b := by
  obtain ⟨notOld,notCopy,notP,notQ,-,hS⟩ := T.hostPassApart
  unfold vertexTensor hostPassNode
  simp only [List.flatMap_cons,List.flatMap_nil,portWord,portColour,Bool.false_eq_true,↓reduceIte,
    List.append_nil,wIn,wSegIn,wSegOut,wOut,wY,wY',ca,ca',cb',cb]
  rw [T.alphabet_coupon_physical (hS false).1 (hS true).1]
  simp only [physicalAlphabet,notCopy,notP,notQ,↓reduceIte,T.hostPassCoupon]
  have hD : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have := hostPassEntryOf_eq T.hostBlock (T.L.host,false) Y (WordNode.dualWord Y) hD (c g.yIn) (c g.yOut) ls lt
    a.val a'.val b'.val b.val a.isLt a'.isLt b'.isLt b.isLt
  simp only [List.singleton_append,List.cons_append,List.nil_append,List.append_assoc] at this ⊢
  rw [this]
  rfl

end ReplayTable

end SymPlGH.Record.Direct
