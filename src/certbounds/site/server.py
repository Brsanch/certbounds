"""Localhost-only static preview HTTP server for CertBounds (no deploy infra)."""

from __future__ import annotations

from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import sys


class _QuietStaticHandler(SimpleHTTPRequestHandler):
    """Static file handler serving UTF-8 JSON/text cleanly from site/_build/."""

    extensions_map = {
        **SimpleHTTPRequestHandler.extensions_map,
        ".json": "application/json; charset=utf-8",
        ".txt": "text/plain; charset=utf-8",
        ".csv": "text/csv; charset=utf-8",
        ".xml": "application/xml; charset=utf-8",
        ".html": "text/html; charset=utf-8",
        ".css": "text/css; charset=utf-8",
        ".js": "application/javascript; charset=utf-8",
        ".svg": "image/svg+xml; charset=utf-8",
        ".png": "image/png",
    }

    def guess_type(self, path: str) -> str:  # type: ignore[override]
        name = Path(path).name
        if name in {"LICENSE", "LICENSE-DATA"}:
            return "text/plain; charset=utf-8"
        return super().guess_type(path)

    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        sys.stderr.write(f"[site-preview] {self.address_string()} - {format % args}\n")


def create_preview_server(
    directory: Path,
    *,
    host: str = "127.0.0.1",
    port: int = 8000,
) -> ThreadingHTTPServer:
    """Create a ThreadingHTTPServer bound to localhost serving directory."""
    handler = partial(_QuietStaticHandler, directory=str(directory.resolve()))
    return ThreadingHTTPServer((host, port), handler)


def serve_site(
    directory: Path,
    *,
    host: str = "127.0.0.1",
    port: int = 8000,
) -> int:
    """Serve the built static site on localhost until KeyboardInterrupt."""
    server = create_preview_server(directory, host=host, port=port)
    bound_host, bound_port = server.server_address[:2]
    print(
        f"Serving CertBounds local preview from {directory.resolve()} at "
        f"http://{bound_host}:{bound_port}/ (Ctrl-C to stop)",
        flush=True,
    )
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopping local preview server.", flush=True)
    finally:
        server.server_close()
    return 0
