# 001 · 只看几层，能恢复整张表吗？

想象两张表在你看过的位置完全相同。把它们相减，得到一张在这些位置全为零的差表。如果符合规则的差表只能是全零表，样本就足够了。

这里约定，若一组坐标按顺序相乘得到同一个群元素，它们就属于同一层。取样时必须取完整的一层。GN32 的素数样本没有这个保证，所以这个判据无法直接交卷。

## 精确命题

设 $G$ 为有限 $p$ 群，$p$ 为素数，$n\ge 0$。考虑从 $G^{n+1}$ 到 $\mathbb F_p$ 的函数，要求能写成 $n+1$ 项之和，其中第 $i$ 项忽略第 $i$ 个坐标。令 $S\subseteq G$，观察有序乘积属于 $S$ 的全部位置。记 $J$ 为群代数 $\mathbb F_p[G]$ 的增广理想。

这些观察唯一确定函数，当且仅当 $S$ 所对应的群代数基向量的像张成商空间 $\mathbb F_p[G]/J^{n+1}$。乘法顺序固定，群可以非交换。

[Lean 源码](Balanced.lean) 中从 `Faces`、`Space` 和 `Determine` 读起，最后查看 `Balanced.determine_quotient`。证明先用群作用找出按乘积分层的不变差表，再把逐坐标差分转成群代数上的线性条件。

## 相关工作

- [Meshulam, Random Balanced Cayley Complexes](https://doi.org/10.1007/s41468-023-00137-6) 使用相近的乘积层模型。这里没有证明一般的谱隙或扩张猜想。
- [Kaiwen Jin 的相关手稿，定理 1](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/640-random-balanced-cayley-obstruction/paper/main.tex) 涉及初等二群的取样障碍。
- [Margolis 的综述，第 4 节](https://arxiv.org/abs/2202.11412) 提供群代数及增广理想的背景。

这些是起始参考，尚未排除已有等价表述。随机取样猜测不在本文件的定理范围内。
