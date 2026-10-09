#!/usr/bin/env python3
"""cds-graph-to-dl.py — конвертер mare-graph.v1 (graph.json) в Datalog-факты.

Извлекает рёбра заданного типа (по умолчанию 'calls' — граф вызовов SYM→SYM) в
факты `edge("src", "tgt").` и дописывает правила транзитивного замыкания `reach`.

Использовался для B0-бенчмарка трека magic sets (#3) на CDS-графе (232k SYM):
полное замыкание `reach` не сходится за 120 с, тогда как достижимость от узла —
единицы–сотни узлов (см. docs/roadmap.md, секция «Обкатка MARE»). Это мотивация
query-directed вычисления.

Пример:
  python tools/cds-graph-to-dl.py path/to/graph.json out.dl --link-type calls
  datalog run out.dl --stats --max-facts 5000000 --timeout-ms 120000
"""
import argparse
import json


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("graph", help="путь к graph.json (mare-graph.v1)")
    ap.add_argument("out", help="выходной .dl")
    ap.add_argument("--link-type", default="calls",
                    help="тип рёбер для экспорта (по умолчанию calls)")
    ap.add_argument("--no-rules", action="store_true",
                    help="не дописывать правила reach (только факты edge)")
    args = ap.parse_args()

    with open(args.graph, encoding="utf-8") as fh:
        data = json.load(fh)

    edges = [(e["source"], e["target"])
             for e in data.get("edges", [])
             if e.get("type") == args.link_type]

    with open(args.out, "w", encoding="utf-8") as out:
        for src, tgt in edges:
            # id содержат дефисы → строковые константы в кавычках.
            out.write(f'edge("{src}", "{tgt}").\n')
        if not args.no_rules:
            out.write("reach(X, Y) :- edge(X, Y).\n")
            out.write("reach(X, Y) :- edge(X, Z), reach(Z, Y).\n")

    print(f"link-type={args.link_type}: {len(edges)} рёбер -> {args.out}")


if __name__ == "__main__":
    main()
